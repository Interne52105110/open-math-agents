import OMAStatements.S_arxiv_2407_21318
import Mathlib

/-!
A geometric sum of length `k * l` factors as the geometric sum of length `k` times the geometric
sum of length `l` in the `k`-th power: `∑_{j < k l} x^j = (∑_{i < k} x^i) (∑_{m < l} (x^k)^m)`
(induction on `l`). The prefactors match because `1 - k l = (1 - k) + k (1 - l)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_21318.main := by
  intro u hu k l
  have key : ∀ (x : ℂ) (k l : ℕ), ∑ j ∈ Finset.range (k * l), x ^ j
      = (∑ i ∈ Finset.range k, x ^ i) * ∑ m ∈ Finset.range l, (x ^ k) ^ m := by
    intro x k l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, ← pow_mul]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add, mul_comm]
  have e0 : (u ^ 2) ^ k = (u ^ k) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hz : u ^ (1 - ((k * l : ℕ) : ℤ)) = u ^ (1 - (k : ℤ)) * (u ^ k) ^ (1 - (l : ℤ)) := by
    rw [← zpow_natCast u k, ← zpow_mul, ← zpow_add₀ hu]
    congr 1
    push_cast
    ring
  unfold OMA.S_arxiv_2407_21318.quantumInteger
  rw [key (u ^ 2) k l, e0, hz]
  ring
