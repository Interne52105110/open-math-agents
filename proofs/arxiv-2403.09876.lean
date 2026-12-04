import OMAStatements.S_arxiv_2403_09876
import Mathlib

/-!
All the coefficients are positive and `t > 0`. If `m = 2 j` every term is nonnegative (even powers
of `x`) and the term `k = j` is positive, so the sum is positive. If `m = 2 j + 1` the sum is `x`
times a sum of positive terms in `x²` when `x ≠ 0`, so it vanishes only for `x = 0`; and for
`x = 0` every term contains a positive power of `0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09876.main := by
  intro m t ht x
  constructor
  · intro h0
    rcases Nat.even_or_odd m with he | ho
    · exfalso
      obtain ⟨j, hj⟩ := he
      have hpos : 0 < OMA.S_arxiv_2403_09876.heatPolynomial m t x := by
        unfold OMA.S_arxiv_2403_09876.heatPolynomial
        refine Finset.sum_pos' (fun k hk => ?_) ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        · have hk1 := Finset.mem_range.mp hk
          have e : m - 2 * k = 2 * (j - k) := by omega
          rw [e, pow_mul]
          positivity
        · have e : m - 2 * j = 0 := by omega
          rw [e, pow_zero]
          positivity
      linarith
    · refine ⟨ho, ?_⟩
      obtain ⟨j, hj⟩ := ho
      by_contra hx
      have hS : OMA.S_arxiv_2403_09876.heatPolynomial m t x
          = x * ∑ k ∈ Finset.range (m / 2 + 1),
              (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ))
                * (x ^ 2) ^ (j - k) * t ^ k := by
        unfold OMA.S_arxiv_2403_09876.heatPolynomial
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 := Finset.mem_range.mp hk
        have e : m - 2 * k = 2 * (j - k) + 1 := by omega
        have e2 : x ^ (m - 2 * k) = (x ^ 2) ^ (j - k) * x := by
          rw [e, pow_succ, pow_mul]
        rw [e2]
        ring
      have P : ∀ y : ℝ, 0 < y → 0 < ∑ k ∈ Finset.range (m / 2 + 1),
          (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ))
            * y ^ (j - k) * t ^ k := fun y hy =>
        Finset.sum_pos (fun k _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
      rw [hS] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact hx h
      · exact (P (x ^ 2) hx2).ne' h
  · rintro ⟨ho, rfl⟩
    obtain ⟨j, hj⟩ := ho
    unfold OMA.S_arxiv_2403_09876.heatPolynomial
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 := Finset.mem_range.mp hk
    have hk' : m - 2 * k ≠ 0 := by omega
    rw [zero_pow hk', mul_zero, zero_mul]
