import OMAStatements.S_mo_41084
import Mathlib

/-!
A domain cannot contain two nonzero elements with zero product.
Send the node to zero and use the two evaluation kernels at zero and one.
-/

open OMA.S_mo_41084 in
theorem OMA.solution : type_of% @OMA.S_mo_41084.main := by
  have no {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
      (e : R ≃+* S) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) (h : a * b = 0) : False := by
    have hz : e.symm a * e.symm b = 0 := by rw [← map_mul, h, map_zero]
    rcases mul_eq_zero.mp hz with u | u
    · exact ha (e.symm.injective (u.trans (map_zero e.symm).symm))
    · exact hb (e.symm.injective (u.trans (map_zero e.symm).symm))
  constructor
  · intro R _ _ r S _ _ hr
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have h : i ≠ j := by simp [i,j]
    refine ⟨fun e => no e (Pi.single i 1) (Pi.single j 1) ?_ ?_ ?_⟩
    · intro u
      simpa using congrFun u i
    · intro u
      simpa using congrFun u j
    · funext a
      by_cases ha : a = i
      · subst a
        simp [h]
      · simp [ha]
  · intro k _ _
    let p : NodalRing k →+* k :=
      Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => 0) (by
        intro x hx
        obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
        simp [nodalPoly])
    let q (a : k) := RingHom.ker (Polynomial.evalRingHom a)
    have prime (a : k) : (q a).IsPrime := by
      exact Ideal.comap_isPrime (Polynomial.evalRingHom a) ⊥
    refine ⟨Polynomial.C.comp p, q 0, q 1, prime 0, prime 1, ?_, ?_, ?_⟩
    · intro e
      have hx : Polynomial.X ∈ q 0 := by simp [q, RingHom.mem_ker]
      rw [e] at hx
      simp [q, RingHom.mem_ker] at hx
    · ext x
      simp [q, Ideal.mem_comap, RingHom.mem_ker]
    · have hp := prime 0
      have hq := prime 1
      exact ⟨fun e => no e (1,0) (0,1) (by simp) (by simp) (by simp)⟩
