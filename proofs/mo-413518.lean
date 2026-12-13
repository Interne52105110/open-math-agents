import OMAStatements.S_mo_413518
import Mathlib

/-!
Cyclicity kills off-diagonal matrix units and identifies all diagonal values.
The sum of any finite number of diagonal units is a contraction, forcing
the common value to vanish by boundedness.
-/

open OMA.S_mo_413518 in
theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hC tr n m
  let T := fun i j => rankOne (e i) (e j)
  have app (i j) (x : H) : T i j x = inner ℂ (e j) x • e i := rfl
  have mul (i j k) : T i j * T j k = T i k := by
    apply ContinuousLinearMap.ext
    intro x
    change T i j (T j k x) = _
    rw [app, app, app, inner_smul_right, inner_self_eq_norm_sq_to_K, he.norm_eq_one]
    simp
  by_cases h : m = n
  · subst m
    have same (i) : τ (T i i) = τ (T n n) := by
      rw [← mul i n i, tr, mul]
    by_contra hn
    have ht : 0 < ‖τ (T n n)‖ := norm_pos_iff.mpr hn
    obtain ⟨k, hk⟩ := exists_nat_gt (|C| / ‖τ (T n n)‖)
    let P := ∑ i ∈ Finset.range k, T i i
    have hP : ‖P‖ ≤ 1 := by
      apply P.opNorm_le_bound zero_le_one
      intro x
      have px : P x = ∑ i ∈ Finset.range k, inner ℂ (e i) x • e i := by
        simp only [P, sum_apply, app]
      have eq : inner ℂ (P x) (P x) = inner ℂ (P x) x := by
        rw [px, sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_smul_left, inner_smul_left, he.inner_right_sum (fun j => inner ℂ (e j) x) hi]
      rw [one_mul]
      by_cases hz : P x = 0
      · simp [hz]
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
      calc
        _ = ‖inner ℂ (P x) (P x)‖ := by simp [inner_self_eq_norm_sq_to_K, pow_two]
        _ ≤ _ := eq ▸ norm_inner_le_norm (𝕜 := ℂ) (P x) x
    have hp : τ P = (k : ℂ) * τ (T n n) := by
      simp [P, map_sum, same]
    have b := (hC P).trans (mul_le_mul (le_abs_self C) hP (norm_nonneg _) (abs_nonneg _))
    rw [hp, norm_mul, Complex.norm_natCast, mul_one] at b
    exact (not_lt.mpr b) ((div_lt_iff₀ ht).mp hk)
  · have z : T n m * T n n = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change T n m (T n n x) = 0
      rw [app, app, inner_smul_right, he.inner_eq_zero h, mul_zero, zero_smul]
    change τ (T n m) = 0
    rw [← mul n n m, tr, z, map_zero]
