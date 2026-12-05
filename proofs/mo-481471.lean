import OMAStatements.S_mo_481471
import Mathlib

/-!
Everything is constant: the stopping times are the constant time one and the integrands the
constant processes `a`, so the first six claims are immediate. The terminal value is
`a * (B 1 - B 0)`. The increment `B 1 - B 0` is standard Gaussian, hence almost surely nonzero,
and wherever it is nonzero the supremum over `a` of `|a * (B 1 - B 0)|` is infinite. So the
integrand is almost everywhere `⊤` and the lower integral is `⊤`.
-/

open MeasureTheory ProbabilityTheory in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun _ => isStoppingTime_const F 1, fun _ _ => measurable_const, fun _ _ => le_rfl,
    fun _ => (continuous_const : Continuous fun _ : ℝ => (1 : ℝ≥0)),
    fun _ => (continuous_fst : Continuous fun p : ℝ × ℝ≥0 => p.1),
    fun a => ⟨|a|, fun _ _ => le_rfl⟩, ?_⟩
  have hsup : ∀ ω, B 1 ω - B 0 ω ≠ 0 →
      (⨆ a : ℝ, ENNReal.ofReal |OMA.S_mo_481471.terminal B a ω|) = ⊤ := by
    intro ω hω
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hpos : 0 < |B 1 ω - B 0 ω| := abs_pos.mpr hω
    refine le_trans (le_of_eq ?_) (le_iSup _ ((r : ℝ) / |B 1 ω - B 0 ω|))
    have h : |OMA.S_mo_481471.terminal B ((r : ℝ) / |B 1 ω - B 0 ω|) ω| = r := by
      show |(r : ℝ) / |B 1 ω - B 0 ω| * (B 1 ω - B 0 ω)| = r
      rw [abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ hpos.ne', NNReal.abs_eq]
    rw [h, ENNReal.ofReal_coe_nnreal]
  have hlaw := hB.toIsPreBrownianReal.hasLaw_sub 1 0
  have hzero : P ((B 1 - B 0) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq]
    exact gaussianReal_absolutelyContinuous 0 (by simp) Real.volume_singleton
  have hae : ∀ᵐ ω ∂P, B 1 ω - B 0 ω ≠ 0 :=
    ae_iff.mpr (measure_mono_null (fun ω hω => by simpa using hω) hzero)
  rw [lintegral_congr_ae (hae.mono fun ω hω => hsup ω hω), lintegral_const, measure_univ,
    mul_one]
