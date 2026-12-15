import OMAStatements.S_mo_353119
import Mathlib

/-!
Two distinct prime linear factors over the parameter ring coincide at zero.
Their product defines a radical ideal with torsion-free quotient. Rescaling
identifies the nonzero fibers, but the zero fiber is not reduced.
-/

open OMA.S_mo_353119 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_353119.main := by
  let x : FamilyRing 2 := X 0
  let y : FamilyRing 2 := X 1
  let t : Base := Polynomial.X
  let z := C t * y - x
  let I := Ideal.span ({x * z} : Set (FamilyRing 2))
  have px : Prime x := X_prime
  have pz : Prime z := by
    let F : FamilyRing 2 →ₐ[Base] FamilyRing 2 := aeval ![z, y]
    have hF : F.comp F = AlgHom.id Base _ := by
      ext i
      fin_cases i <;> simp [F, z, x, y, algebraMap_eq]
    let e := AlgEquiv.ofAlgHom F F hF hF
    have he : e x = z := by change F (X 0) = z; simp [F]
    rw [← he, MulEquiv.prime_iff]
    exact px
  have nd : ¬ x ∣ z := by
    intro h
    have a := map_dvd (eval ![(0 : Base), 1]) h
    simp [z, y, x, t] at a
  have mem (p : FamilyRing 2) : p ∈ I ↔ x ∣ p ∧ z ∣ p := by
    unfold I
    rw [Ideal.mem_span_singleton]
    refine ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩, ?_⟩
    rintro ⟨h, q, rfl⟩
    obtain ⟨r, hr⟩ := (px.dvd_or_dvd h).resolve_left nd
    exact ⟨r, by rw [hr]; ring⟩
  have radical : I.IsRadical := by
    rintro p ⟨n, hn⟩
    rw [mem] at hn ⊢
    exact ⟨px.dvd_of_dvd_pow hn.1, pz.dvd_of_dvd_pow hn.2⟩
  have tf : Module.IsTorsionFree Base (FamilyRing 2 ⧸ I) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    intro h
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have hh : Ideal.Quotient.mk I (C r * q) = 0 := by
      rw [← smul_eq_C_mul]
      exact (map_smul (Ideal.Quotient.mkₐ Base I) r q).trans h
    rw [Ideal.Quotient.eq_zero_iff_mem, mem] at hh ⊢
    refine ⟨(px.dvd_or_dvd hh.1).resolve_left ?_, (pz.dvd_or_dvd hh.2).resolve_left ?_⟩
    · intro hd
      exact hr (by simpa [x] using map_dvd (eval (0 : Fin 2 → Base)) hd)
    · intro hd
      exact hr (by simpa [z, x, y] using map_dvd (eval (0 : Fin 2 → Base)) hd)
  have fib (c : ℂ) : fiber I c = Ideal.span
      ({X 0 * (C c * X 1 - X 0)} : Set (FiberRing 2)) := by
    simp [fiber, I, Ideal.map_span, x, z, y, t]
  refine ⟨2, I, ⟨?_, radical, inferInstance, ?_⟩, ?_⟩
  · let A := homogeneousSubmodule (Fin 2) Base
    let _ : GradedAlgebra A := MvPolynomial.gradedAlgebra
    apply Ideal.homogeneous_span A
    rintro p (rfl : p = x * z)
    exact ⟨2, (isHomogeneous_X Base (0 : Fin 2)).mul
      (((isHomogeneous_X Base (1 : Fin 2)).C_mul t).sub (isHomogeneous_X Base 0))⟩
  · intro c d hc hd
    let F (a : ℂ) : FiberRing 2 →ₐ[ℂ] FiberRing 2 := aeval ![X 0, C a * X 1]
    have scale (a b : ℂ) : (C b * (C a * X (1 : Fin 2))) = C (b * a) * X 1 := by
      rw [map_mul, mul_assoc]
    have inv (a b : ℂ) (h : b * a = 1) : (F a).comp (F b) = AlgHom.id ℂ _ := by
      ext i
      fin_cases i <;> simp [F, algebraMap_eq, scale, h]
    let e := AlgEquiv.ofAlgHom (F (d / c)) (F (c / d))
      (inv _ _ (by field_simp)) (inv _ _ (by field_simp))
    refine ⟨Ideal.quotientEquivAlg _ _ e ?_⟩
    rw [fib, fib, Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {(F (d / c)) (X 0 * (C c * X 1 - X 0))}
    simp [F, algebraMap_eq, scale, mul_div_cancel₀ d hc]
  · rintro ⟨J, K, _, hK, _, ⟨e⟩, _⟩
    have red := (Ideal.isRadical_iff_quotient_reduced K).mp hK
    let u : FiberRing 2 := X 0
    have hu : (Ideal.Quotient.mk (fiber I 0) u) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, fib, Ideal.mem_span_singleton]
      simp [u, sq]
    have h0 := (show IsNilpotent (e (Ideal.Quotient.mk (fiber I 0) u)) from
      ⟨2, by rw [← map_pow, hu, map_zero]⟩).eq_zero
    have h := e.injective (h0.trans (map_zero e).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, fib, Ideal.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    have hu' : u ≠ 0 := X_ne_zero _
    have bad : 1 = (C (0 : ℂ) * X 1 - u) * q := by
      apply mul_left_cancel₀ hu'
      rw [mul_one, ← mul_assoc]
      exact hq
    have absurdity := congrArg (eval (0 : Fin 2 → ℂ)) bad
    simp [u] at absurdity
