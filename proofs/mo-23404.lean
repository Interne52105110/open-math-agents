import OMAStatements.S_mo_23404
import Mathlib

/-!
Write D w for the difference vector at U w and D₀ for the one at 0. Each coordinate U w i has
law uniform on (-1, 1], so its integrals are ∫ U w i = 0 and ∫ (U w i)^2 = 1/3.
Upper bound: ∫ ‖D‖² = ‖D₀‖² + m/3 coordinatewise, and (∫ ‖D‖)² ≤ ∫ ‖D‖² because the integral of
(‖D‖ - ∫ ‖D‖)² is nonnegative on a probability space. Lower bound: ⟪D₀, D w⟫ ≤ ‖D₀‖ ‖D w‖ and
the left side integrates to ‖D₀‖², so ‖D₀‖² ≤ ‖D₀‖ ∫ ‖D‖.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  have hmeas : ∀ i, Measurable (fun w => U w i) := fun i => (hU i).measurable
  have hunif : ∀ g : ℝ → ℝ,
      ∫ x, g x ∂OMA.S_mo_23404.uniform = 2⁻¹ * ∫ x in (-1 : ℝ)..1, g x := by
    intro g
    rw [OMA.S_mo_23404.uniform, integral_smul_measure,
      intervalIntegral.integral_of_le (by norm_num), smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  have hcomp : ∀ i (g : ℝ → ℝ), Continuous g →
      ∫ w, g (U w i) ∂μ = ∫ x, g x ∂OMA.S_mo_23404.uniform := by
    intro i g hg
    rw [← (hU i).map_eq, integral_map (hU i).measurable.aemeasurable hg.aestronglyMeasurable]
  have hintc : ∀ i (g : ℝ → ℝ), Continuous g → Integrable (fun w => g (U w i)) μ := by
    intro i g hg
    have h1 : Integrable g OMA.S_mo_23404.uniform :=
      Integrable.smul_measure hg.integrableOn_Ioc (by simp)
    rw [← (hU i).map_eq] at h1
    exact (integrable_map_measure hg.aestronglyMeasurable (hU i).measurable.aemeasurable).mp h1
  have m1 : ∫ x, x ∂OMA.S_mo_23404.uniform = 0 := by
    rw [hunif, integral_id]
    norm_num
  have m2 : ∫ x, x ^ 2 ∂OMA.S_mo_23404.uniform = 1 / 3 := by
    rw [hunif, integral_pow]
    norm_num
  have e1 : ∀ i, ∫ w, U w i ∂μ = 0 := fun i => (hcomp i (fun x => x) continuous_id).trans m1
  have e2 : ∀ i, ∫ w, U w i ^ 2 ∂μ = 1 / 3 := fun i =>
    (hcomp i (fun x => x ^ 2) (continuous_pow 2)).trans m2
  have iU : ∀ i, Integrable (fun w => U w i) μ := fun i => hintc i (fun x => x) continuous_id
  have iU2 : ∀ i, Integrable (fun w => U w i ^ 2) μ := fun i =>
    hintc i (fun x => x ^ 2) (continuous_pow 2)
  have iD : ∀ i, Integrable (fun w => target i - U w i) μ := fun i =>
    (integrable_const _).sub (iU i)
  have iT : ∀ i, Integrable (fun w => target i * (target i - U w i)) μ := fun i =>
    (iD i).const_mul _
  have iL1 : ∀ i, Integrable (fun w => target i ^ 2 - 2 * target i * U w i) μ := fun i =>
    (integrable_const _).sub ((iU i).const_mul _)
  have i2 : ∀ i, Integrable (fun w => (target i - U w i) ^ 2) μ := fun i =>
    hintc i (fun x => (target i - x) ^ 2) (by fun_prop)
  have c1 : ∀ i, ∫ w, (target i - U w i) ∂μ = target i := by
    intro i
    rw [integral_sub (integrable_const _) (iU i), e1, integral_const]
    simp
  have c2 : ∀ i, ∫ w, (target i - U w i) ^ 2 ∂μ = target i ^ 2 + 1 / 3 := by
    intro i
    have e : (fun w => (target i - U w i) ^ 2) =
        fun w => (target i ^ 2 - 2 * target i * U w i) + U w i ^ 2 := by
      funext w
      ring
    rw [e, integral_add (iL1 i) (iU2 i), integral_sub (integrable_const _) ((iU i).const_mul _),
      integral_const_mul, e1, e2, integral_const]
    simp
  have hN : ∀ u : Fin m → ℝ, ‖OMA.S_mo_23404.differences known target u‖ ^ 2 =
      ∑ j, known j ^ 2 + ∑ i, (target i - u i) ^ 2 := by
    intro u
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [OMA.S_mo_23404.differences, Fintype.sum_sum_type]
  have hN0 : ‖OMA.S_mo_23404.differences known target 0‖ ^ 2 =
      ∑ j, known j ^ 2 + ∑ i, target i ^ 2 := by
    simpa using hN 0
  have hIP : ∀ u : Fin m → ℝ, ∑ j, known j ^ 2 + ∑ i, target i * (target i - u i) ≤
      ‖OMA.S_mo_23404.differences known target 0‖ *
        ‖OMA.S_mo_23404.differences known target u‖ := by
    intro u
    have h := real_inner_le_norm (OMA.S_mo_23404.differences known target 0)
      (OMA.S_mo_23404.differences known target u)
    have hi : inner ℝ (OMA.S_mo_23404.differences known target 0)
        (OMA.S_mo_23404.differences known target u) =
        ∑ j, known j ^ 2 + ∑ i, target i * (target i - u i) := by
      simp [OMA.S_mo_23404.differences, PiLp.inner_apply, Fintype.sum_sum_type, sq, mul_comm]
    linarith
  have iS2 : Integrable (fun w => ∑ i, (target i - U w i) ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => i2 i)
  have iST : Integrable (fun w => ∑ i, target i * (target i - U w i)) μ :=
    integrable_finsetSum _ (fun i _ => iT i)
  have hQ2 : ∀ w, ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2 =
      ∑ j, known j ^ 2 + ∑ i, (target i - U w i) ^ 2 := fun w => hN (U w)
  have iQ2 : Integrable (fun w => ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2) μ := by
    rw [funext hQ2]
    exact (integrable_const _).add iS2
  have hQ2v : ∫ w, ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2 ∂μ =
      ‖OMA.S_mo_23404.differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    rw [funext hQ2, integral_add (integrable_const _) iS2, integral_finsetSum _ (fun i _ => i2 i),
      integral_const, hN0]
    simp only [c2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, probReal_univ, one_smul]
    ring
  have hQm : AEStronglyMeasurable
      (fun w => ‖OMA.S_mo_23404.differences known target (U w)‖) μ := by
    have e : (fun w => ‖OMA.S_mo_23404.differences known target (U w)‖) =
        fun w => Real.sqrt (∑ j, known j ^ 2 + ∑ i, (target i - U w i) ^ 2) := by
      funext w
      rw [← hQ2 w, Real.sqrt_sq (norm_nonneg _)]
    rw [e]
    exact (measurable_const.add (Finset.measurable_sum _
      (fun i _ => (measurable_const.sub (hmeas i)).pow_const 2))).sqrt.aestronglyMeasurable
  have iQ : Integrable (fun w => ‖OMA.S_mo_23404.differences known target (U w)‖) μ :=
    Integrable.mono' ((integrable_const 1).add iQ2) hQm (Filter.Eventually.of_forall (fun w => by
      show ‖‖OMA.S_mo_23404.differences known target (U w)‖‖ ≤
        1 + ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖OMA.S_mo_23404.differences known target (U w)‖ - 1),
        norm_nonneg (OMA.S_mo_23404.differences known target (U w))]))
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ w, ‖OMA.S_mo_23404.differences known target (U w)‖ ∂μ :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact integral_nonneg (fun w => norm_nonneg _)
  rw [← hc]
  constructor
  · have hLv : ∫ w, (∑ j, known j ^ 2 + ∑ i, target i * (target i - U w i)) ∂μ =
        ‖OMA.S_mo_23404.differences known target 0‖ ^ 2 := by
      rw [integral_add (integrable_const _) iST, integral_finsetSum _ (fun i _ => iT i),
        integral_const, hN0]
      simp only [integral_const_mul, c1, probReal_univ, one_smul, sq]
    have iL : Integrable (fun w => ∑ j, known j ^ 2 + ∑ i, target i * (target i - U w i)) μ :=
      (integrable_const _).add iST
    have hmono := integral_mono iL (iQ.const_mul
      ‖OMA.S_mo_23404.differences known target 0‖) (fun w => hIP (U w))
    rw [hLv, integral_const_mul, ← hc] at hmono
    nlinarith [norm_nonneg (OMA.S_mo_23404.differences known target 0)]
  · have hexp : ∫ w, (‖OMA.S_mo_23404.differences known target (U w)‖ - c) ^ 2 ∂μ =
        ∫ w, ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2 ∂μ - c ^ 2 := by
      have e : (fun w => (‖OMA.S_mo_23404.differences known target (U w)‖ - c) ^ 2) =
          fun w => (‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2 -
            2 * c * ‖OMA.S_mo_23404.differences known target (U w)‖) + c ^ 2 := by
        funext w
        ring
      have iE : Integrable (fun w => ‖OMA.S_mo_23404.differences known target (U w)‖ ^ 2 -
          2 * c * ‖OMA.S_mo_23404.differences known target (U w)‖) μ :=
        iQ2.sub (iQ.const_mul _)
      rw [e, integral_add iE (integrable_const _),
        integral_sub iQ2 (iQ.const_mul _), integral_const_mul, integral_const, ← hc]
      simp only [probReal_univ, one_smul]
      ring
    have hvar : 0 ≤ ∫ w, (‖OMA.S_mo_23404.differences known target (U w)‖ - c) ^ 2 ∂μ :=
      integral_nonneg (fun w => sq_nonneg _)
    rw [hexp, hQ2v] at hvar
    exact (le_abs_self c).trans (Real.abs_le_sqrt (by linarith))
