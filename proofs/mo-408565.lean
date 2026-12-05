import OMAStatements.S_mo_408565
import Mathlib

/-!
The set is the interval (0, min r 1), whose volume is ofReal (min r 1), so V r = max (min r 1) 0.
Near 0 we have |r| = 2 V r - r, so differentiability of V at 0 would make abs differentiable at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    have hs : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    rw [OMA.S_mo_408565.V, hs, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero]
  refine ⟨hV, fun h => ?_⟩
  have heq : (abs : ℝ → ℝ) =ᶠ[nhds 0] fun r => 2 * OMA.S_mo_408565.V r - r := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with r hr
    rw [hV, min_eq_left hr.2.le]
    rcases le_total r 0 with h0 | h0
    · rw [max_eq_right h0, abs_of_nonpos h0]
      ring
    · rw [max_eq_left h0, abs_of_nonneg h0]
      ring
  have hd : DifferentiableAt ℝ (fun r => 2 * OMA.S_mo_408565.V r - r) 0 :=
    (h.const_mul 2).sub differentiableAt_fun_id
  exact not_differentiableAt_abs_zero (hd.congr_of_eventuallyEq heq)
