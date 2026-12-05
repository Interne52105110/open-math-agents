import OMAStatements.S_arxiv_1811_10975
import Mathlib

/-!
By induction on the time step, each temperature equals the intensity times a polynomial in the
conductivity; combining them with the weights gives the surrogate polynomials. The posterior is the
prior with density `L / Z`, where the likelihood `L` is continuous with values in `(0, 1]`.
-/

open MeasureTheory Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_10975.main := by
  intro d n dt D H b w times
  have hQ : ∀ t : ℕ, ∃ Q : Fin d → Polynomial ℝ, ∀ (p : ℝ × ℝ) (i : Fin d),
      OMA.S_arxiv_1811_10975.temp dt D H b p t i = p.2 * (Q i).eval p.1 := by
    intro t
    induction t with
    | zero => exact ⟨0, fun p i => by simp [OMA.S_arxiv_1811_10975.temp]⟩
    | succ t ih =>
      obtain ⟨Q, hQt⟩ := ih
      refine ⟨fun i => Q i + C dt * (C (b t i) - ∑ j, (X * C (D i j) + C (H i j)) * Q j),
        fun p i => ?_⟩
      have h1 : OMA.S_arxiv_1811_10975.temp dt D H b p (t + 1) i =
          OMA.S_arxiv_1811_10975.temp dt D H b p t i + dt * (p.2 * b t i -
            ∑ j, (p.1 * D i j + H i j) * OMA.S_arxiv_1811_10975.temp dt D H b p t j) := rfl
      rw [h1]
      simp only [hQt, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_finsetSum]
      have h2 : ∑ j, (p.1 * D i j + H i j) * (p.2 * (Q j).eval p.1) =
          p.2 * ∑ j, (p.1 * D i j + H i j) * (Q j).eval p.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      ring
  choose Q hQ using hQ
  have hA : ∀ (p : ℝ × ℝ) k, p.2 * (∑ i, C (w i) * Q (times k) i).eval p.1 =
      ∑ i, w i * OMA.S_arxiv_1811_10975.temp dt D H b p (times k) i := by
    intro p k
    simp only [eval_finsetSum, eval_mul, eval_C, hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun k => ∑ i, C (w i) * Q (times k) i, hA, ?_⟩
  intro prior _ y σ hσ L Z
  have hLc : Continuous L := Real.continuous_exp.comp (((continuous_finsetSum _ fun k _ =>
    (continuous_const.sub (continuous_snd.mul ((Polynomial.continuous _).comp
      continuous_fst))).pow 2).neg).div_const _)
  have hLpos : ∀ p, 0 < L p := fun p => Real.exp_pos _
  have hLle : ∀ p, L p ≤ 1 := fun p => Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (Finset.sum_nonneg fun k _ => sq_nonneg _)) (by positivity))
  have hLi : Integrable L prior := Integrable.mono' (integrable_const (1 : ℝ))
    hLc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (hLpos p)]
      exact hLle p)
  have hZ : 0 < Z := integral_exp_pos hLi
  have hZ1 : Z ≤ 1 := (integral_mono hLi (integrable_const 1) hLle).trans_eq (by simp)
  have hpost : ∀ s, MeasurableSet s → prior.withDensity (fun p => ENNReal.ofReal (L p / Z)) s =
      ENNReal.ofReal ((∫ p in s, L p ∂prior) / Z) := by
    intro s hs
    rw [withDensity_apply _ hs, ← integral_div, ofReal_integral_eq_lintegral_ofReal
      (hLi.div_const Z).restrict (Filter.Eventually.of_forall fun p => (div_pos (hLpos p) hZ).le)]
  have hreal : ∀ s, MeasurableSet s →
      (prior.withDensity (fun p => ENNReal.ofReal (L p / Z))).real s =
        (∫ p in s, L p ∂prior) / Z := by
    intro s hs
    rw [measureReal_def, hpost s hs, ENNReal.toReal_ofReal
      (div_nonneg (setIntegral_nonneg hs fun p _ => (hLpos p).le) hZ.le)]
  have hprob : IsProbabilityMeasure (prior.withDensity (fun p => ENNReal.ofReal (L p / Z))) :=
    ⟨by rw [hpost _ MeasurableSet.univ, Measure.restrict_univ, div_self hZ.ne', ENNReal.ofReal_one]⟩
  refine ⟨hZ, hZ1, prior.withDensity (fun p => ENNReal.ofReal (L p / Z)), hprob, hreal,
    fun A hA' => ?_⟩
  rw [map_measureReal_apply measurable_fst hA', hreal _ (measurable_fst hA')]
  have hLeq : ∀ p, L p = Real.exp (-(∑ k, (y k -
      ∑ i, w i * OMA.S_arxiv_1811_10975.temp dt D H b p (times k) i) ^ 2) / (2 * σ ^ 2)) :=
    fun p => by simp only [L, hA]
  simp only [hLeq]
