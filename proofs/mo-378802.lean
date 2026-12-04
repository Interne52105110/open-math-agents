import OMAStatements.S_mo_378802
import Mathlib

/-!
The identity holds for every sequence `a` in place of `θ (k + 1) / (k + 1) ^ z`. Write
`A k = ∑_{j < k} a j` and `g k = (-1) ^ k * binom(n, k) * A k`. Pascal's rule
`binom(n + 1, k + 1) = binom(n, k) + binom(n, k + 1)` and `A (k + 1) = A k + a k` give
`(-1) ^ k * binom(n + 1, k + 1) * A (k + 1) = (-1) ^ k * binom(n, k) * a k + (g k - g (k + 1))`.
Summing over `k ≤ n`, the differences telescope to `g 0 - g (n + 1)`, which is zero because
`A 0 = 0` and `binom(n, n + 1) = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  have key : ∀ a : ℕ → ℂ,
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 1), a j := by
    intro a
    have hterm : ∀ k : ℕ,
        (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * ∑ j ∈ Finset.range (k + 1), a j =
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k +
            ((-1 : ℂ) ^ k * (n.choose k : ℂ) * ∑ j ∈ Finset.range k, a j -
              (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) *
                ∑ j ∈ Finset.range (k + 1), a j) := by
      intro k
      rw [Nat.choose_succ_succ', Finset.sum_range_succ]
      push_cast
      ring
    have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 1), a j =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k +
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ k * (n.choose k : ℂ) * ∑ j ∈ Finset.range k, a j -
              (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) *
                ∑ j ∈ Finset.range (k + 1), a j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hterm k
    rw [hsum, Finset.sum_range_sub'
      (fun k => (-1 : ℂ) ^ k * (n.choose k : ℂ) * ∑ j ∈ Finset.range k, a j)]
    simp
  exact key fun k => θ (k + 1) / ((k : ℂ) + 1) ^ z
