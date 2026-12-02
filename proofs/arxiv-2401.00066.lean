import OMAStatements.S_arxiv_2401_00066
import Mathlib

/-!
By induction on m, (e + 1) (e + 2) ⋯ (e + m) = ∑ k ≤ m, e ^ k * stirlingFirst (m + 1) (k + 1),
using the recurrence stirlingFirst (m + 2) (k + 1) = (m + 1) * stirlingFirst (m + 1) (k + 1)
+ stirlingFirst (m + 1) k. With b = m + 1 the left side of the claim is
m ! * (e + m).choose m = (e + 1).ascFactorial m, which is that product.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb _
  have Q : ∀ m : ℕ, ∏ i ∈ range m, (e + 1 + i) =
      ∑ k ∈ range (m + 1), e ^ k * Nat.stirlingFirst (m + 1) (k + 1) := by
    intro m
    induction m with
    | zero =>
      rw [prod_range_zero, sum_range_one, pow_zero, one_mul, Nat.stirlingFirst_self]
    | succ m ih =>
      have hsplit : ∀ k, e ^ k * Nat.stirlingFirst (m + 1 + 1) (k + 1) =
          e ^ k * Nat.stirlingFirst (m + 1) (k + 1) * (m + 1) +
            e ^ k * Nat.stirlingFirst (m + 1) k := by
        intro k
        rw [Nat.stirlingFirst_succ_succ]
        ring
      have hB : ∑ i ∈ range (m + 1), e ^ (i + 1) * Nat.stirlingFirst (m + 1) (i + 1) =
          e * ∑ i ∈ range (m + 1), e ^ i * Nat.stirlingFirst (m + 1) (i + 1) := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
      have hC : ∑ k ∈ range (m + 1), e ^ k * Nat.stirlingFirst (m + 1) (k + 1) * (m + 1) =
          (∑ k ∈ range (m + 1), e ^ k * Nat.stirlingFirst (m + 1) (k + 1)) * (m + 1) := by
        rw [sum_mul]
      rw [prod_range_succ, ih, sum_congr rfl (fun k _ => hsplit k), sum_add_distrib,
        sum_range_succ (fun k => e ^ k * Nat.stirlingFirst (m + 1) (k + 1) * (m + 1)),
        sum_range_succ' (fun k => e ^ k * Nat.stirlingFirst (m + 1) k),
        Nat.stirlingFirst_eq_zero_of_lt (by omega : m + 1 < m + 1 + 1),
        Nat.stirlingFirst_succ_zero, hB, hC]
      ring
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [← Q m, show m + 1 - 1 = m by omega, show m + 1 + e - 1 = e + m by omega,
    Nat.choose_symm_add, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
