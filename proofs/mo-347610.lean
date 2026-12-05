import OMAStatements.S_mo_347610
import Mathlib

/-!
3^n = (1+2)^n = ∑_{k ≤ n} 2^(n-k) C(n,k). Keep only the terms k ≤ n/3; for those,
2^(n - n/3) ≤ 2^(n-k), which gives the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  calc 2 ^ (n - n / 3) * (∑ k ∈ Finset.range (n / 3 + 1), Nat.choose n k)
      = ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * Nat.choose n k := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (n / 3 + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k :=
        Finset.sum_le_sum fun k hk => by
          rw [one_pow, one_mul]
          have hk' := Finset.mem_range.1 hk
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    _ = 3 ^ n := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, add_pow]
        simp only [Nat.cast_id]
