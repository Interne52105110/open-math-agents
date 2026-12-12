import OMAStatements.S_mo_498663
import Mathlib

/-!
Central factors cancel in conjugation. Evaluate the commutator on representatives of each class.
-/

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := by
  intro E _
  have aux (z x y : E) (h : z ∈ Subgroup.center E) :
      z * x * y * (z * x)⁻¹ = x * y * x⁻¹ := by
    rw [mul_inv_rev, mul_assoc z, ← mul_assoc (z * (x * y)), mul_assoc z (x * y),
      ← Subgroup.mem_center_iff.mp h, mul_inv_cancel_right]
  have inv (a b : E) (ha : a ∈ Subgroup.center E) (hb : b ∈ Subgroup.center E)
      (x y : E) : a * x * (b * y) * (a * x)⁻¹ * (b * y)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
    rw [aux a x _ ha, ← mul_assoc, Subgroup.mem_center_iff.mp hb x, mul_assoc b,
      mul_assoc b, mul_inv_rev, ← mul_assoc, mul_assoc b,
      ← Subgroup.mem_center_iff.mp hb, mul_inv_cancel_right]
  refine ⟨inv, ⟨fun u v => u.out * v.out * u.out⁻¹ * v.out⁻¹, ?_⟩⟩
  intro x y
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (s := Subgroup.center E) x
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (s := Subgroup.center E) y
  dsimp only
  rw [ha, hb, Subgroup.mem_center_iff.mp a.property x, Subgroup.mem_center_iff.mp b.property y]
  exact inv _ _ a.property b.property x y
