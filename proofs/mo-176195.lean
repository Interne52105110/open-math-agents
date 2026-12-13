import OMAStatements.S_mo_176195
import Mathlib

/-!
Conjugation carries inner derivations to inner derivations. The complementary part is killed by the projection even after conjugation.
-/

open OMA.S_mo_176195 in
theorem OMA.solution : type_of% @OMA.S_mo_176195.main := by
  intro k G L _ _ _ _ Ad m p φ h1 hm hb hi _ hp hz hr hs hφ g h
  have hc : Ad g ∘ₗ adMap k L (φ h) ∘ₗ Ad g⁻¹ = adMap k L (Ad g (φ h)) := by
    ext x
    change Ad g ⁅φ h, Ad g⁻¹ x⁆ = ⁅Ad g (φ h), x⁆
    rw [hb]
    have hx : Ad g (Ad g⁻¹ x) = x := by
      change (Ad g ∘ₗ Ad g⁻¹) x = x
      rw [← hm, mul_inv_cancel, h1]
      rfl
    rw [hx]
  have ht := hz _ (hs g _ (hr (Ad h)))
  rw [← hφ, LinearMap.sub_comp, LinearMap.comp_sub, hc, map_sub, hp] at ht
  apply hi
  rw [hφ, hm, hm, LinearMap.comp_assoc]
  exact sub_eq_zero.mp ht
