import OMAStatements.S_mo_480436
import Mathlib

/-!
(1), (3), (4) are coordinate computations. (2): with the constant fields e2, e3 at a point with
p 0 = 1, the maps q ↦ J4 q e2 and q ↦ J4 q e3 are affine, and coordinate 1 of the Nijenhuis tensor
is -1. (5): J2 is a constant linear equivalence Je with Je (Je v) = -v, so the derivative of
q ↦ J2 q (Z q) is Je composed with that of Z (no differentiability needed), and the four terms cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480436.main := by
  have h1 : ∀ p v, OMA.S_mo_480436.J4 p (OMA.S_mo_480436.J4 p v) = -v := by
    intro p v
    ext i
    fin_cases i <;> simp [OMA.S_mo_480436.J4] <;> ring
  have h3 : OMA.S_mo_480436.PreservesN OMA.S_mo_480436.J4 := by
    intro p _ v hv
    obtain ⟨hv2, hv3⟩ := hv
    simp [OMA.S_mo_480436.TangentToN, OMA.S_mo_480436.J4, hv2, hv3]
  have h4 : OMA.S_mo_480436.RestrictsToStandard OMA.S_mo_480436.J4 := by
    intro p _ v hv
    obtain ⟨hv2, hv3⟩ := hv
    ext i
    fin_cases i <;> simp [OMA.S_mo_480436.J4, hv2, hv3]
  have h2 : ¬ OMA.S_mo_480436.Integrable OMA.S_mo_480436.J4 := by
    intro h
    have eA : (fun q : Fin 4 → ℝ => OMA.S_mo_480436.J4 q (Pi.single 2 1)) =
        fun q => (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (Pi.single 0 1 : Fin 4 → ℝ) q + Pi.single 3 1 := by
      funext q
      ext i
      fin_cases i <;> simp [OMA.S_mo_480436.J4]
    have eB : (fun q : Fin 4 → ℝ => OMA.S_mo_480436.J4 q (Pi.single 3 1)) =
        fun q => (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (-Pi.single 1 1 : Fin 4 → ℝ) q + -Pi.single 2 1 := by
      funext q
      ext i
      fin_cases i <;> simp [OMA.S_mo_480436.J4]
    have hA : ∀ p, fderiv ℝ (fun q : Fin 4 → ℝ => OMA.S_mo_480436.J4 q (Pi.single 2 1)) p =
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (Pi.single 0 1 : Fin 4 → ℝ) := by
      intro p
      rw [eA]
      exact (ContinuousLinearMap.hasFDerivAt _).add_const _ |>.fderiv
    have hB : ∀ p, fderiv ℝ (fun q : Fin 4 → ℝ => OMA.S_mo_480436.J4 q (Pi.single 3 1)) p =
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (-Pi.single 1 1 : Fin 4 → ℝ) := by
      intro p
      rw [eB]
      exact (ContinuousLinearMap.hasFDerivAt _).add_const _ |>.fderiv
    have hc := congrFun (h (fun _ => (Pi.single 2 1 : Fin 4 → ℝ))
      (fun _ => (Pi.single 3 1 : Fin 4 → ℝ)) (fun _ => 1)) 1
    simp only [OMA.S_mo_480436.nijenhuis, OMA.S_mo_480436.lieBracket, hA, hB,
      fderiv_const_apply] at hc
    norm_num [OMA.S_mo_480436.J4, Pi.single_apply, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] at hc
  have h5 : OMA.S_mo_480436.Integrable OMA.S_mo_480436.J2 := by
    obtain ⟨Je, hJe⟩ : ∃ Je : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ), ∀ v, Je v = ![-(v 1), v 0] := by
      let Le : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun v => ![-(v 1), v 0]
          invFun := fun v => ![v 1, -(v 0)]
          map_add' := by
            intro x y
            ext i
            fin_cases i <;> simp [add_comm]
          map_smul' := by
            intro c x
            ext i
            fin_cases i <;> simp
          left_inv := by
            intro x
            ext i
            fin_cases i <;> simp
          right_inv := by
            intro x
            ext i
            fin_cases i <;> simp }
      exact ⟨Le.toContinuousLinearEquiv, fun v => rfl⟩
    have hJ2 : ∀ q w, OMA.S_mo_480436.J2 q w = Je w := by
      intro q w
      rw [hJe]
      rfl
    have hJJ : ∀ v, Je (Je v) = -v := by
      intro v
      rw [hJe, hJe]
      ext i
      fin_cases i <;> simp
    have key : ∀ (Z : (Fin 2 → ℝ) → Fin 2 → ℝ) p,
        fderiv ℝ (fun q => Je (Z q)) p = (Je : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).comp (fderiv ℝ Z p) :=
      fun Z p => Je.comp_fderiv
    intro X Y p
    simp only [OMA.S_mo_480436.nijenhuis, OMA.S_mo_480436.lieBracket, hJ2, key,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub, hJJ]
    abel
  exact ⟨h1, h2, h3, h4, h5⟩
