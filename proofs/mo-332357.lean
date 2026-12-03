import OMAStatements.S_mo_332357
import Mathlib

/-!
Polar coordinates. Removing the origin (a null set), the homeomorphism
homeomorphUnitSphereProd sends μ restricted to the nonzero vectors to the product of μ.toSphere
and volumeIoiPow (n - 1). The set where ‖T x‖ < 1 corresponds to the pairs (u, r) with
r * ‖T u‖ < 1, whose slice at u is the interval (0, ‖T u‖⁻¹) (‖T u‖ > 0 by injectivity), of
volumeIoiPow measure (‖T u‖⁻¹) ^ n / n.
-/

open MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_332357.main := by
  intro V E _ _ _ _ _ _ _ _ μ _ T hT
  have hA : MeasurableSet {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) * ‖T (p.1 : V)‖ < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS : μ {x | ‖T x‖ < 1} = μ ({x | ‖T x‖ < 1} ∩ ({0} : Set V)ᶜ) := by
    rw [← Set.sdiff_eq, measure_sdiff_null (measure_singleton _)]
  have h2 : μ ({x | ‖T x‖ < 1} ∩ ({0} : Set V)ᶜ)
      = μ.comap Subtype.val (Subtype.val ⁻¹' {x | ‖T x‖ < 1} : Set ({0}ᶜ : Set V)) := by
    rw [comap_subtype_coe_apply (measurableSet_singleton 0).compl,
      image_preimage_eq_inter_range, Subtype.range_coe]
  have hset : (Subtype.val ⁻¹' {x | ‖T x‖ < 1} : Set ({0}ᶜ : Set V)) =
      homeomorphUnitSphereProd V ⁻¹'
        {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) * ‖T (p.1 : V)‖ < 1} := by
    ext x
    have hx : ‖(x : V)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    have e1 : ((homeomorphUnitSphereProd V x).2 : ℝ) = ‖(x : V)‖ := by simp
    have e2 : ((homeomorphUnitSphereProd V x).1 : V) = ‖(x : V)‖⁻¹ • (x : V) := by simp
    show ‖T (x : V)‖ < 1 ↔
      ((homeomorphUnitSphereProd V x).2 : ℝ) * ‖T ((homeomorphUnitSphereProd V x).1 : V)‖ < 1
    rw [e1, e2, map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc, mul_inv_cancel₀ hx,
      one_mul]
  rw [hS, h2, hset,
    (Measure.measurePreserving_homeomorphUnitSphereProd μ).measure_preimage hA.nullMeasurableSet,
    Measure.prod_apply hA]
  refine lintegral_congr fun u => ?_
  have hpos : 0 < ‖T (u : V)‖ := norm_pos_iff.mpr fun h =>
    ne_of_mem_sphere u.2 one_ne_zero (hT (h.trans (map_zero T).symm))
  have hpre : Prod.mk u ⁻¹'
      {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) * ‖T (p.1 : V)‖ < 1}
      = Iio (⟨‖T (u : V)‖⁻¹, inv_pos.mpr hpos⟩ : Ioi (0 : ℝ)) := by
    ext r
    show (r : ℝ) * ‖T (u : V)‖ < 1 ↔ (r : ℝ) < ‖T (u : V)‖⁻¹
    rw [← one_div, lt_div_iff₀ hpos]
  have hn : 0 < Module.finrank ℝ V := Module.finrank_pos
  rw [hpre, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn, Nat.cast_pred hn, sub_add_cancel]
