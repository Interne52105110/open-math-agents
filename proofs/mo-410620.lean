import OMAStatements.S_mo_410620
import Mathlib

/-!
Factor out a first order approximation to the root. The remaining error
is divisible by the square of the old one. Degrees obstruct a section,
and precomposition reflects conjugacy by injectivity.
-/

open OMA.S_mo_410620 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410620.main := by
  have root {A : Type} [CommRing A] {n : ℕ} (hn : IsUnit (n : A))
      {v : A} (hv : IsNilpotent v) : ∃ y : A, IsUnit y ∧ y ^ n = 1 + v := by
    obtain ⟨m, hm⟩ := hv
    have H : v ^ (m+1) = 0 := by rw [pow_succ, hm, zero_mul]
    clear hm
    induction m generalizing v with
    | zero =>
      simp at H
      exact ⟨1, isUnit_one, by simp [H]⟩
    | succ m ih =>
      let a : A := ↑(hn.unit⁻¹)
      have ha : (n : A) * a = 1 := hn.unit.mul_inv
      have exp (j : ℕ) : ∃ b : A, (1 + v*a)^j = 1 + j*(v*a) + v^2*b := by
        induction j with
        | zero => exact ⟨0, by simp⟩
        | succ j hj =>
          obtain ⟨b,hb⟩ := hj
          exact ⟨b*(1+v*a) + j*a^2, by rw [pow_succ,hb,Nat.cast_succ]; ring⟩
      obtain ⟨b,hb⟩ := exp n
      rw [mul_left_comm, ha, mul_one] at hb
      have hu : IsUnit (1 + v*a) :=
        (show IsNilpotent (v*a) from ⟨_, by rw [mul_pow,H,zero_mul]⟩).isUnit_one_add
      let u := (hu.pow n).unit
      have he : (↑u : A) = 1 + v + v^2*b := hb
      obtain ⟨y,hy,ey⟩ := ih (v := v^2 * (-b * ↑(u⁻¹))) (by
        rw [mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : m+1+1 ≤ 2*(m+1)) H, zero_mul])
      refine ⟨(1+v*a)*y, hu.mul hy, ?_⟩
      rw [mul_pow,ey]
      change (↑u : A) * _ = _
      linear_combination he - v^2*b * u.mul_inv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u
    obtain ⟨h,k⟩ := isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
    exact ⟨h, fun i hi => k i (by omega)⟩
  · intro A _ n _ h v hv
    exact root h hv
  · intro R _ n hn h hr u
    obtain ⟨h0,hk⟩ := isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
    obtain ⟨c,hc⟩ := hr _ h0
    let a := (C (u.val.coeff 0) : R[X])
    have ha : IsUnit a := h0.map C
    let b : R[X] := ↑(ha.unit⁻¹)
    have hab : a * b = 1 := ha.unit.mul_inv
    have hv : IsNilpotent (u.val - a) := by
      apply Polynomial.isNilpotent_iff.mpr
      intro i
      by_cases hi : i = 0
      · simp [hi,a]
      · simpa [a,coeff_C,hi] using hk i hi
    have h' : IsUnit (n : R[X]) := by simpa using h.map (C : R →+* R[X])
    obtain ⟨y,_,ey⟩ := root h' ((Commute.all _ b).isNilpotent_mul_right hv)
    have eq : (C c * y)^n = u.val := by
      rw [mul_pow, ← map_pow, hc,ey]
      change a * _ = _
      linear_combination (u.val-a)*hab
    exact ⟨Units.ofPow u (C c*y) (by omega : n ≠ 0) eq, Units.ext eq⟩
  · intro p hp k _ _ _
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨by simp [artinSchreierPoly, derivative_X_pow], ?_, ?_⟩
    · intro f a
      rw [map_natCast, ← frobenius_def, map_add, map_natCast, frobenius_def]
      ring
    · intro f hf
      by_cases h : f.natDegree = 0
      · have hb := natDegree_sub_le (f^p) f
        rw [hf,natDegree_X,natDegree_pow,h] at hb
        simp at hb
      · have hlt : f.natDegree < (f^p).natDegree := by
          rw [natDegree_pow]
          nlinarith [hp.two_le, Nat.pos_of_ne_zero h]
        have e := natDegree_sub_eq_left_of_natDegree_lt hlt
        rw [hf,natDegree_X] at e
        omega
  · intro p P Q _ _ f hf G _ _ hG
    obtain ⟨hi,hs⟩ := hf G hG
    have sur : Function.Surjective (pullbackConjHom (G := G) f) := by
      intro z
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep z
      obtain ⟨ψ,rfl⟩ := hs φ
      exact ⟨Quotient.mk _ ψ,rfl⟩
    refine ⟨⟨?_,sur⟩, ?_⟩
    · intro x y
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep x
      obtain ⟨ψ,rfl⟩ := Quotient.exists_rep y
      intro e
      obtain ⟨g,hg⟩ := Quotient.exact e
      have he : ψ = (MulAut.conj g).toMonoidHom.comp φ := hi (by ext t; exact hg t)
      exact Quotient.sound ⟨g, fun t => by rw [he]; rfl⟩
    · intro h
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,rfl⟩ := sur y
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep a
      obtain ⟨ψ,rfl⟩ := Quotient.exists_rep b
      have e : φ = ψ := by ext t; rw [h.elim t 1, map_one, map_one]
      rw [e]
