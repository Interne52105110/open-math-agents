import OMAStatements.S_mo_206987

/-!
Almost everywhere `(θhat - θ) * score ≤ |θhat - θ| * |score| ≤ K * |θhat - θ|`. Integrating,
`1 = ∫ (θhat - θ) * score ≤ K * ∫ |θhat - θ|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score h1 h2 h3 K hK hs
  have hint : MeasureTheory.Integrable (fun ω => K * |θhat ω - θ|) μ := h1.abs.const_mul K
  have hle : ∫ ω, (θhat ω - θ) * score ω ∂μ ≤ ∫ ω, K * |θhat ω - θ| ∂μ := by
    refine MeasureTheory.integral_mono_ae h2 hint ?_
    filter_upwards [hs] with ω hω
    calc (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = K * |θhat ω - θ| := mul_comm _ _
  rw [h3, MeasureTheory.integral_const_mul] at hle
  rw [div_le_iff₀ hK, mul_comm]
  exact hle
