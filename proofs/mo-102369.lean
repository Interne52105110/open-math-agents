import OMAStatements.S_mo_102369
import Mathlib

/-!
Borel–Cantelli gives an eventual bound on the first error. Add the deterministic error and use convergence to zero. The explicit estimates form a shifted p-series.
-/

open MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  constructor <;> intro Ω _ μ X M I ε δ h he hd hb
  case' right =>
    have hs : Summable (fun i : ℕ => (((i+1 : ℝ)^2)⁻¹)) := by
      simpa using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))
    replace h : (∑' i : ℕ, μ {ω | ε i < |X i ω - M i|}) ≠ ⊤ :=
      (lt_of_le_of_lt (ENNReal.tsum_le_tsum h) hs.tsum_ofReal_lt_top).ne
  all_goals
    filter_upwards [ae_eventually_notMem h] with ω hw
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hw, (he.add hd).eventually (gt_mem_nhds (show 0 + 0 < r by simpa))] with i hi hi'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((abs_sub_le _ (M i) _).trans (add_le_add (le_of_not_gt hi) (hb i))) hi'
