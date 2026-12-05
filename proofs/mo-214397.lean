import OMAStatements.S_mo_214397
import Mathlib

/-!
The operator norm is bounded by the Frobenius norm (Cauchy-Schwarz row by row). By the reverse
triangle inequality the event is contained in `{t ^ 2 ≤ S}` with `S = ∑ (X i j - E X i j) ^ 2`,
and Markov's inequality bounds its probability by `E S / t ^ 2 = ∑ Var (X i j) / t ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214397.main := by
  intro Ω _ μ _ n X hX t ht
  have hfro : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
    intro M
    have hF : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
    have hb : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖ ≤
        Real.sqrt (∑ i, ∑ j, M i j ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x‖ ^ 2 ≤
          (∑ i, ∑ j, M i j ^ 2) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x) i = ∑ j, M i j * x j := rfl
        rw [hi]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)),
        ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hF]
      exact Real.sqrt_le_sqrt hsq
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖ ^ 2
        ≤ (Real.sqrt (∑ i, ∑ j, M i j ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = ∑ i, ∑ j, M i j ^ 2 := Real.sq_sqrt hF
  set m : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i j ∂μ with hm
  have hint : ∀ i j, MeasureTheory.Integrable (fun ω => (X ω i j - m i j) ^ 2) μ :=
    fun i j => ((hX i j).sub (MeasureTheory.memLp_const (m i j))).integrable_sq
  have hS_int : MeasureTheory.Integrable (fun ω => ∑ i, ∑ j, (X ω i j - m i j) ^ 2) μ :=
    MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => hint i j
  have hS_eq : ∫ ω, ∑ i, ∑ j, (X ω i j - m i j) ^ 2 ∂μ =
      ∑ i, ∑ j, ProbabilityTheory.variance (fun ω => X ω i j) μ := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (ProbabilityTheory.variance_eq_integral (hX i j).aemeasurable).symm
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => ∑ i, ∑ j, (X ω i j - m i j) ^ 2)
    (Filter.Eventually.of_forall fun ω =>
      show (0 : ℝ) ≤ ∑ i, ∑ j, (X ω i j - m i j) ^ 2 by positivity) hS_int (t ^ 2)
  rw [hS_eq] at hmarkov
  have hsub : {ω | t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) m‖|} ⊆
      {ω | t ^ 2 ≤ ∑ i, ∑ j, (X ω i j - m i j) ^ 2} := by
    intro ω hω
    have h1 : t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) m‖| := hω
    have h2 : |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) m‖| ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω - m)‖ := by
      rw [map_sub]
      exact abs_norm_sub_norm_le _ _
    have h4 : t ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω - m)‖ ^ 2 :=
      pow_le_pow_left₀ ht.le (h1.trans h2) 2
    exact h4.trans (hfro (X ω - m))
  have hmono := MeasureTheory.measureReal_mono (μ := μ) hsub
  have key := le_trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg t)) hmarkov
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact key
