import OMAStatements.S_mo_149880
import Mathlib

/-!
The map to the rationalized quotient factors through the image of c.
Divisibility extends it to V, and pure tensors show the extension is onto.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_149880.main := by
  intro Z V _ _ _ _ c K h
  let T := TensorProduct ℤ ℚ (Z ⧸ K)
  let _ : DivisibleBy T ℤ := {
    div := fun x n => (n : ℚ)⁻¹ • x
    div_zero := fun x => by simp
    div_cancel := fun {n} x hn => by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn),
        one_smul] }
  let q : Z →+ T := ((TensorProduct.mk ℤ ℚ (Z ⧸ K) 1).toAddMonoidHom).comp
    (QuotientAddGroup.mk' K)
  have hk : c.rangeRestrict.ker ≤ q.ker := by
    rw [AddMonoidHom.ker_rangeRestrict]
    intro x hx
    change TensorProduct.tmul ℤ (1 : ℚ) (QuotientAddGroup.mk' K x) = 0
    rw [show QuotientAddGroup.mk' K x = 0 from (QuotientAddGroup.eq_zero_iff x).mpr (h hx),
      TensorProduct.tmul_zero]
  let d := c.rangeRestrict.liftOfSurjective c.rangeRestrict_surjective ⟨q, hk⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible T).extension_property_addMonoidHom
    c.range.subtype Subtype.val_injective d
  let F : V →ₗ[ℚ] T := f.toRatLinearMap
  have he (z : Z) : F (c z) = q z := by
    change (f.comp c.range.subtype) (c.rangeRestrict z) = q z
    rw [hf]
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hs : Function.Surjective F := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero F⟩
    | tmul r y =>
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective K y
      refine ⟨r • c z, ?_⟩
      rw [map_smul, he]
      change r • TensorProduct.tmul ℤ (1 : ℚ) _ = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add F x y⟩
  have hfin := Module.Finite.of_surjective F hs
  exact ⟨hfin, LinearMap.finrank_le_finrank_of_surjective hs⟩
