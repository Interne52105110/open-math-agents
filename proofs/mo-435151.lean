import OMAStatements.S_mo_435151
import Mathlib

/-!
A unit vector has a nonzero coordinate, and dividing by the absolute value of that coordinate
makes it equal to 1 or -1 without changing the signs of the pairings. Conversely a vector with a
coordinate equal to 1 or -1 has sum of squares at least 1, and dividing by the square root of that
sum gives a unit vector with the same signs of the pairings.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have hex : ∃ j, u j ≠ 0 := by
      by_contra hne
      have h0 : ∀ j, u j = 0 := fun j => by
        by_contra hj
        exact hne ⟨j, hj⟩
      have hz : (∑ j, u j ^ 2) = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j]; norm_num
      rw [hz] at hu
      exact zero_ne_one hu
    obtain ⟨j, hj⟩ := hex
    have hc : 0 < |u j|⁻¹ := inv_pos.mpr (abs_pos.mpr hj)
    refine ⟨j, fun l => |u j|⁻¹ * u l, ?_, fun i hi => ?_⟩
    · rcases abs_cases (u j) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left
        show |u j|⁻¹ * u j = 1
        rw [h1]
        exact inv_mul_cancel₀ hj
      · right
        show |u j|⁻¹ * u j = -1
        rw [h1, inv_neg, neg_mul, inv_mul_cancel₀ hj]
    · show 0 ≤ ∑ l, |u j|⁻¹ * u l * x i l
      have e : ∑ l, |u j|⁻¹ * u l * x i l = |u j|⁻¹ * ∑ l, u l * x i l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
      rw [e]
      exact mul_nonneg hc.le (hS i hi)
  · rintro ⟨j, v, hj, hS⟩
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∑ l, v l ^ 2 := ⟨_, rfl⟩
    have hvj : v j ^ 2 = 1 := by
      rcases hj with h | h <;> rw [h] <;> norm_num
    have hN1 : 1 ≤ N := by
      rw [hNdef, ← hvj]
      exact Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l))
        (Finset.mem_univ j)
    have hN : 0 < N := lt_of_lt_of_le one_pos hN1
    refine ⟨fun l => v l / Real.sqrt N, ?_, fun i hi => ?_⟩
    · show ∑ l, (v l / Real.sqrt N) ^ 2 = 1
      have e : ∀ l, (v l / Real.sqrt N) ^ 2 = v l ^ 2 / N := fun l => by
        rw [div_pow, Real.sq_sqrt hN.le]
      calc ∑ l, (v l / Real.sqrt N) ^ 2 = ∑ l, v l ^ 2 / N :=
            Finset.sum_congr rfl fun l _ => e l
        _ = (∑ l, v l ^ 2) / N := (Finset.sum_div _ _ _).symm
        _ = 1 := by
            rw [← hNdef]
            exact div_self hN.ne'
    · show 0 ≤ ∑ l, v l / Real.sqrt N * x i l
      have e : ∑ l, v l / Real.sqrt N * x i l = (∑ l, v l * x i l) / Real.sqrt N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      exact div_nonneg (hS i hi) (Real.sqrt_nonneg N)
