import OMAStatements.S_mo_229385
import Mathlib

/-!
Collapse the sums on singletons and add the rescaling exponents.
For both integrals factor out each constant after exchanging sum and integral.
-/

open OMA.S_mo_229385 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_229385.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ s scale i k
    unfold sobolevInner rescaledWavelet waveletBasis
    constructor
    · rw [tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
      by_cases h : i = k
      · subst k
        simp
      · simp [h]
    · rw [tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
      by_cases h : i = k
      · subst k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, if_true]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [show 2 * (scale i : ℝ) * s + -((scale i : ℝ) * s) + -((scale i : ℝ) * s) = 0 by ring,
          Real.rpow_zero]
      · simp [h]
  · intro X ι _ μ s scale c Ψ F hi hn
    have hs (x : X) : 0 ≤ ∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    simp only [Real.sq_sqrt (hs _)]
    simp only [mul_pow, ← mul_assoc]
    rw [integral_finsetSum F (fun i h => (hi i h).const_mul _)]
    exact Finset.sum_congr rfl fun i h => by rw [integral_const_mul, hn i h, mul_one]
  · intro X ι _ _ μ s scale c Ψ hm hn
    rw [lintegral_tsum (fun i => by fun_prop)]
    apply tsum_congr
    intro i
    simp only [mul_pow, ← mul_assoc]
    have hp : 0 ≤ (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2 := by positivity
    simp only [ENNReal.ofReal_mul hp]
    rw [lintegral_const_mul _ (by fun_prop), hn, mul_one]
