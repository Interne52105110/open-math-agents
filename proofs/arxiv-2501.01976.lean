import OMAStatements.S_arxiv_2501_01976
import Mathlib

/-!
With b t = 1 + t / γ > 0 for t ≥ 0, the cumulative function is 1 - 1 / b ^ α, whose derivative
(chain rule for real powers and quotient rule) is (α / γ) / b ^ (1 + α), the density.
The density is nonnegative and the cumulative function tends to 1 at infinity, since b ^ α tends
to infinity. The improper fundamental theorem of calculus gives integrability and the integral
1 - cumulative 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _hα1 hγ
  have key : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (OMA.S_arxiv_2501_01976.cumulative α γ)
      (OMA.S_arxiv_2501_01976.density α γ t) t := by
    intro t ht
    have hbpos : 0 < 1 + t / γ := by
      have := div_nonneg (Set.mem_Ici.mp ht) hγ.le
      linarith
    have hP : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos hbpos α
    have hb : HasDerivAt (fun y : ℝ => 1 + y / γ) (1 / γ) t :=
      ((hasDerivAt_id' t).div_const γ).const_add 1
    have h := ((hasDerivAt_const t (1 : ℝ)).fun_div
      (hb.rpow_const (p := α) (Or.inl hbpos.ne')) hP.ne').const_sub 1
    unfold OMA.S_arxiv_2501_01976.cumulative OMA.S_arxiv_2501_01976.density
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one hbpos.ne', Real.rpow_add hbpos, Real.rpow_one]
    have hPne := hP.ne'
    generalize 1 + t / γ = B at hPne ⊢
    linear_combination (α * γ⁻¹ * B⁻¹ * (B ^ α)⁻¹) * mul_inv_cancel₀ hPne
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ OMA.S_arxiv_2501_01976.density α γ t := by
    intro t ht
    have hbpos : 0 < 1 + t / γ := by
      have := div_nonneg (Set.mem_Ioi.mp ht).le hγ.le
      linarith
    exact div_nonneg (div_nonneg hα.le hγ.le) (Real.rpow_nonneg hbpos.le _)
  have hlim : Filter.Tendsto (OMA.S_arxiv_2501_01976.cumulative α γ) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + t / γ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.atTop_div_const hγ)
    have h2 := ((tendsto_rpow_atTop hα).comp h1).inv_tendsto_atTop
    have h3 := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop
      (nhds 1)).sub h2
    rw [sub_zero] at h3
    refine h3.congr (fun t => ?_)
    show 1 - ((1 + t / γ) ^ α)⁻¹ = 1 - 1 / (1 + t / γ) ^ α
    rw [one_div]
  have h0 : OMA.S_arxiv_2501_01976.cumulative α γ 0 = 0 := by
    simp only [OMA.S_arxiv_2501_01976.cumulative, zero_div, add_zero, Real.one_rpow, div_one,
      sub_self]
  refine ⟨h0, fun t ht => key t (Set.mem_Ici.mpr (le_of_lt ht)), ?_, ?_⟩
  · exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' key hnonneg hlim
  · rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' key hnonneg hlim, h0, sub_zero]
