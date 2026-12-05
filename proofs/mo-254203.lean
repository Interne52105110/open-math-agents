import OMAStatements.S_mo_254203
import Mathlib

/-!
Take a normed bump `rho` with support the open unit ball and `u = 1`. Then `deriv u = 0`, so the
right side of the printed estimate is `0`. For `x` in `[1,2]` and `eps ≤ 1/2`, `x / eps ≥ 2`, so
`rho (x / eps) = 0` and the printed mollification vanishes: the left side is the sup norm of `1`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254203.main := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext x
    simp
  refine ⟨φ.normed volume, fun _ => 1, φ.contDiff_normed, φ.hasCompactSupport_normed,
    φ.support_normed_eq, φ.nonneg_normed, φ.integral_normed, contDiff_const,
    memLp_top_const 1, ?_, isCompact_Icc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  · rw [hd]
    exact memLp_top_const 0
  rintro ⟨C, -, delta, hdelta, h⟩
  have heps : 0 < min (delta / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have key := h (min (delta / 2) (1 / 2)) heps (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  rw [hd, eLpNorm_zero', mul_zero] at key
  have hzero : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      φ.normed volume (x / min (delta / 2) (1 / 2)) = 0 := by
    intro x hx
    have h2 : 2 ≤ x / min (delta / 2) (1 / 2) := by
      rw [le_div_iff₀ heps]
      linarith [min_le_right (delta / 2) (1 / 2), hx.1]
    by_contra hne
    have hmem := Function.mem_support.mpr hne
    rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    linarith [le_abs_self (x / min (delta / 2) (1 / 2))]
  have hae : (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x -
      OMA.S_mo_254203.printedMollification (fun _ => 1) (φ.normed volume)
        (min (delta / 2) (1 / 2)) x) =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] fun _ => (1 : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [OMA.S_mo_254203.printedMollification]
    rw [hzero x hx]
    simp
  have hμ : volume.restrict (Set.Icc (1 : ℝ) 2) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    norm_num
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top, eLpNormEssSup_const _ hμ] at key
  simp at key
