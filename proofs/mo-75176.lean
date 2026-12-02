import OMAStatements.S_mo_75176
import Mathlib

/-!
Bound C(2k,k) by 2^k * 2^k, so each term is at most (C(m,k) 2^k) (C(n,k) 2^k). The sum of these
products is at most the product of the full sums, which are 3^m and 3^n by the binomial theorem.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  have hS : ∀ p : ℕ, ∑ k ∈ range (p + 1), p.choose k * 2 ^ k = 3 ^ p := by
    intro p
    have h := add_pow (2 : ℕ) 1 p
    rw [show (2 : ℕ) + 1 = 3 from rfl] at h
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [one_pow, mul_one, Nat.cast_id, mul_comm]
  unfold OMA.S_mo_75176.hyper3F2
  calc ∑ k ∈ range (min m n + 1), m.choose k * n.choose k * (2 * k).choose k
      ≤ ∑ k ∈ range (min m n + 1),
          (m.choose k * 2 ^ k) * ∑ l ∈ range (n + 1), n.choose l * 2 ^ l := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have h1 : (2 * k).choose k ≤ 2 ^ k * 2 ^ k := by
          rw [← pow_add, ← two_mul]
          exact Nat.choose_le_two_pow _ _
        have h2 : n.choose k * 2 ^ k ≤ ∑ l ∈ range (n + 1), n.choose l * 2 ^ l :=
          Finset.single_le_sum (f := fun l => n.choose l * 2 ^ l) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
        calc m.choose k * n.choose k * (2 * k).choose k
            ≤ m.choose k * n.choose k * (2 ^ k * 2 ^ k) := by gcongr
          _ = (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by ring
          _ ≤ _ := by gcongr
    _ = (∑ k ∈ range (min m n + 1), m.choose k * 2 ^ k) *
          ∑ l ∈ range (n + 1), n.choose l * 2 ^ l := by rw [Finset.sum_mul]
    _ ≤ (∑ k ∈ range (m + 1), m.choose k * 2 ^ k) *
          ∑ l ∈ range (n + 1), n.choose l * 2 ^ l := by
        apply Nat.mul_le_mul_right
        apply Finset.sum_le_sum_of_subset
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
    _ = 3 ^ (m + n) := by rw [hS, hS, pow_add]
