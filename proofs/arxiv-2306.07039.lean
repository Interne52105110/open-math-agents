import OMAStatements.S_arxiv_2306_07039
import Mathlib

/-!
Combine the powers. With T = sum of (i+1) and S = sum of (i+1)(n-(i+1)), induction gives
2T = n(n+1) and 6S + n(n+1) = n^2(n+1), hence 6(2S + T) = n(n+1)(2n+1).
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07039.main := by
  intro n q
  rw [← pow_add, ← pow_add]
  congr 1
  have hT : ∀ m, 2 * ∑ i ∈ range m, (i + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
  have hS : ∀ m, 6 * ∑ i ∈ range m, (i + 1) * (m - (i + 1)) + m * (m + 1)
      = m * m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have e : ∑ i ∈ range (k + 1), (i + 1) * (k + 1 - (i + 1))
          = ∑ i ∈ range k, (i + 1) * (k - (i + 1)) + ∑ i ∈ range k, (i + 1) := by
        rw [sum_range_succ, Nat.sub_self, mul_zero, add_zero, ← sum_add_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        rw [mem_range] at hi
        have h1 : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by omega
        rw [h1, mul_add, mul_one]
      rw [e]
      have h2 := hT k
      linarith
  have h1 := hS n
  have h2 := hT n
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  linarith
