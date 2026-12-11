import OMAStatements.S_mo_209849
import Mathlib

/-!
Let `c = 2 t + 2` and `n = k + 1` with `c ^ 2 ≤ k`. On `Bool × Fin n` with the uniform measure
put `X i ω = c` if `ω = (true, i)` and `0` otherwise. The maximum is `c` on `{true} × Fin n`
and `0` elsewhere, so its mean is `c / 2 = t + 1` and it deviates from it by `t + 1 > t`
everywhere, while `Var (X i) ≤ E (X i ^ 2) = c ^ 2 / (2 n) ≤ 1`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  intro t ht
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * t + 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have ht1 : 0 < t + 1 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c ^ 2 ≤ k := ⟨⌈c ^ 2⌉₊, Nat.le_ceil _⟩
  have hk2 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hk3 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  obtain ⟨X, hX⟩ : ∃ X : Fin (k + 1) → Bool × Fin (k + 1) → ℝ,
      ∀ i ω, X i ω = if ω = (true, i) then c else 0 := ⟨_, fun _ _ => rfl⟩
  have hp : ∀ ω : Bool × Fin (k + 1),
      ((PMF.uniformOfFintype (Bool × Fin (k + 1))) ω).toReal = 1 / (2 * ((k : ℝ) + 1)) := by
    intro ω
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [one_div]
  have hM : ∀ ω : Bool × Fin (k + 1),
      Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) = if ω.1 = true then c else 0 := by
    rintro ⟨b, j⟩
    cases b
    · have hne : ∀ i : Fin (k + 1), ¬ ((false, j) : Bool × Fin (k + 1)) = (true, i) :=
        fun i h => by simp at h
      have hfun : (fun i => X i (false, j)) = fun _ => 0 := by
        funext i
        rw [hX, if_neg (hne i)]
      rw [hfun, Finset.sup'_const]
      simp
    · rw [if_pos rfl]
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => by
          rw [hX]
          split_ifs
          exacts [le_rfl, hc0.le]
      · exact Finset.le_sup'_of_le _ (Finset.mem_univ j)
          (le_of_eq (by rw [hX, if_pos rfl]))
  have hsum : ∑ ω : Bool × Fin (k + 1), (if ω.1 = true then c else 0) = ((k : ℝ) + 1) * c := by
    rw [Fintype.sum_prod_type]
    simp
  have hint : ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
      ∂(PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure = t + 1 := by
    rw [PMF.integral_eq_sum]
    simp_rw [hM, hp, smul_eq_mul]
    rw [← Finset.mul_sum, hsum, hc, div_mul_eq_mul_div, one_mul, div_eq_iff hk2]
    ring
  refine ⟨k + 1, ⟨Nat.succ_ne_zero k⟩, Bool × Fin (k + 1), inferInstance,
    (PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure, inferInstance, X,
    fun i => ⟨.of_discrete, .of_discrete, ?_⟩, ?_⟩
  · have hX2 : ∀ ω, (X i ^ 2) ω = if ω = (true, i) then c ^ 2 else 0 := by
      intro ω
      rw [Pi.pow_apply, hX]
      split_ifs <;> simp
    have hE : ∫ ω, (X i ^ 2) ω ∂(PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure
        = 1 / (2 * ((k : ℝ) + 1)) * c ^ 2 := by
      rw [PMF.integral_eq_sum]
      simp_rw [hX2, hp, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (true, i),
        if_pos (Finset.mem_univ _)]
    refine (variance_le_expectation_sq
      (Measurable.of_discrete.aestronglyMeasurable)).trans ?_
    rw [hE, div_mul_eq_mul_div, one_mul, div_le_one hk3]
    linarith
  · intro M
    have hMint : ∫ x, M x ∂(PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure = t + 1 := hint
    have hset : {ω | t < |M ω - ∫ x, M x ∂(PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure|}
        = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      show t < |M ω - ∫ x, M x ∂(PMF.uniformOfFintype (Bool × Fin (k + 1))).toMeasure|
      rw [hMint, show M ω = _ from hM ω]
      by_cases h : ω.1 = true
      · rw [if_pos h, hc, show 2 * t + 2 - (t + 1) = t + 1 by ring, abs_of_pos ht1]
        linarith
      · rw [if_neg h, zero_sub, abs_neg, abs_of_pos ht1]
        linarith
    rw [hset, measure_univ]
