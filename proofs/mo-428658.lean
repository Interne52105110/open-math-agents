import OMAStatements.S_mo_428658
import Mathlib

/-!
Every entry of an orthogonal matrix has absolute value at most one (its row has unit length), so
`|tr (R M)| ≤ ∑ |M i j|` and the integrand lies between `exp (-entrySum M)` and `exp (entrySum M)`.
It is continuous, hence measurable, and bounded, hence integrable; integrating the pointwise bounds
against a probability measure gives the claim.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  have hent : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ, ∀ i j, |R.val i j| ≤ 1 := by
    intro R i j
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 : R.val i j * R.val i j ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun k => R.val i k * Matrix.transpose R.val k i)
        (fun k _ => mul_self_nonneg (R.val i k)) (Finset.mem_univ j)
    exact abs_le_one_iff_mul_self_le_one.mpr h2
  have htr : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      |Matrix.trace (R.val * M)| ≤ OMA.S_mo_428658.entrySum M := by
    intro R
    unfold OMA.S_mo_428658.entrySum
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, ∑ j, |R.val i j * M j i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |M j i| := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hent R i j)
      _ = ∑ i, ∑ j, |M i j| := Finset.sum_comm
  have hlo : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      Real.exp (-OMA.S_mo_428658.entrySum M) ≤ Real.exp (Matrix.trace (R.val * M)) :=
    fun R => Real.exp_le_exp.mpr (abs_le.mp (htr R)).1
  have hup : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      Real.exp (Matrix.trace (R.val * M)) ≤ Real.exp (OMA.S_mo_428658.entrySum M) :=
    fun R => Real.exp_le_exp.mpr (abs_le.mp (htr R)).2
  have hval : Continuous fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.val :=
    continuous_induced_dom
  have hcont : Continuous fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M)) :=
    Real.continuous_exp.comp ((hval.matrix_mul continuous_const).matrix_trace)
  have hint : Integrable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) μ :=
    Integrable.of_bound hcont.measurable.aestronglyMeasurable
      (Real.exp (OMA.S_mo_428658.entrySum M)) (ae_of_all _ fun R => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hup R)
  constructor
  · calc Real.exp (-OMA.S_mo_428658.entrySum M)
          = ∫ _ : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (-OMA.S_mo_428658.entrySum M) ∂μ := by
            rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) hint hlo
  · calc (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.val * M)) ∂μ)
          ≤ ∫ _ : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (OMA.S_mo_428658.entrySum M) ∂μ :=
            integral_mono hint (integrable_const _) hup
      _ = Real.exp (OMA.S_mo_428658.entrySum M) := by
            rw [integral_const, probReal_univ, one_smul]
