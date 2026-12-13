import OMAStatements.S_mo_312910
import Mathlib

/-!
Normalize each nonzero representative. Positive rescaling preserves normalization, and inclusion of the unit sphere provides a continuous inverse.
-/

open OMA.S_mo_312910 in
theorem OMA.solution : type_of% @OMA.S_mo_312910.main := by
  intro n
  let E := EuclideanSpace ℝ (Fin (n+1))
  let S := posRaySetoid n
  let f : {x : E // x ≠ 0} → {x : E // ‖x‖ = 1} :=
    fun x => ⟨‖x.val‖⁻¹ • x.val, by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
  have hf : Continuous f := by
    exact ((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      continuous_subtype_val).subtype_mk _
  have he : ∀ a b, S.r a b → f a = f b := by
    rintro a b ⟨r, hr, h⟩
    apply Subtype.ext
    change ‖a.val‖⁻¹ • a.val = ‖b.val‖⁻¹ • b.val
    rw [h, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
  let g : {x : E // ‖x‖ = 1} → {x : E // x ≠ 0} :=
    fun x => ⟨x.val, norm_ne_zero_iff.mp (by rw [x.property]; exact one_ne_zero)⟩
  refine ⟨{ toFun := Quotient.lift f he
            invFun := fun x => Quotient.mk S (g x)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := hf.quotient_lift he
            continuous_invFun := continuous_quotient_mk'.comp
              (show Continuous g from continuous_subtype_val.subtype_mk _) }⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ v => exact Quotient.sound ⟨‖v.val‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr v.property), rfl⟩
  · intro x
    apply Subtype.ext
    change ‖x.val‖⁻¹ • x.val = x.val
    rw [x.property, inv_one, one_smul]
