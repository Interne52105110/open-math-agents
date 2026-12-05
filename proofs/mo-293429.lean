import OMAStatements.S_mo_293429
import Mathlib

/-!
For `s < -1` the integrand is at least `((-s) ^ α) ^ 2 = (-s) ^ (2 * α)`, so integrability on
`Iio t` would give integrability of `x ↦ x ^ (2 * α)` on `Ioi 1` (after `s ↦ -s`), which forces
`2 * α < -1`, contradicting `-(1/2) < α`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293429.main := by
  intro α t hα ht hint
  have hsub : Set.Iio (-1 : ℝ) ⊆ Set.Iio t := fun s hs => lt_trans (Set.mem_Iio.mp hs) (by linarith)
  have h1 : MeasureTheory.IntegrableOn (fun s : ℝ => (-s) ^ (2 * α)) (Set.Iio (-1)) := by
    refine MeasureTheory.Integrable.mono' (hint.mono_set hsub)
      ((measurable_neg.pow_const _).aestronglyMeasurable) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Iio).mpr
      (Filter.Eventually.of_forall fun s hs => ?_)
    have hs' : s < -1 := hs
    have hpos : 0 < -s := by linarith
    have hmax : max (-s) 0 = -s := max_eq_left hpos.le
    have ha : 0 ≤ (t - s) ^ α := Real.rpow_nonneg (by linarith) α
    have hb : 0 ≤ (-s) ^ α := Real.rpow_nonneg hpos.le α
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _), hmax,
      show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul hpos.le, Real.rpow_two]
    nlinarith
  have h2 : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (2 * α)) (Set.Ioi 1) := by
    have := h1.comp_neg_Ioi (c := 1)
    simpa only [neg_neg] using this
  have h3 := (integrableOn_Ioi_rpow_iff zero_lt_one).mp h2
  linarith
