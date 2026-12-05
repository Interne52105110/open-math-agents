import OMAStatements.S_mo_470961
import Mathlib

/-!
Generalise to every starting point `x` and induct on `n`. Splitting the subsets of `range (n+1)`
according to whether they contain `n`, the step is either a lazy step (factor `1-p`) or a real
move (factor `p`), matching the recursion of `hit p q` against that of `hit 1 (q/p)`.
At the target the identity reduces to the binomial theorem `(p + (1-p))^(n+1) = 1`.
-/

open OMA.S_mo_470961 in
theorem OMA.solution : type_of% @OMA.S_mo_470961.main := by
  intro p q hp _ _ T _ n
  have hp0 : p ≠ 0 := ne_of_gt hp
  have h0 : ∀ a b x, hit a b T 0 x = if x = T then 1 else 0 := fun _ _ _ => rfl
  have hs : ∀ a b k x, hit a b T (k+1) x = if x = T then 1 else
      (1-a) * hit a b T k x + ((a+b)/2) * hit a b T k (x+1) + ((a-b)/2) * hit a b T k (x-1) :=
    fun _ _ _ _ => rfl
  have hA : ∀ a b k, hit a b T k T = 1 := by
    intro a b k
    cases k with
    | zero => rw [h0, if_pos rfl]
    | succ k => rw [hs, if_pos rfl]
  have key : ∀ k : ℕ, p^(k+1) * (q/p) = p^k * q := by
    intro k
    linear_combination (p^k * q) * mul_inv_cancel₀ hp0
  have main : ∀ (n : ℕ) (x : ℤ), hit p q T n x = ∑ s ∈ (Finset.range n).powerset,
      p^s.card * (1-p)^(n-s.card) * hit 1 (q/p) T s.card x := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        pow_zero, Nat.sub_zero, pow_zero, one_mul, one_mul, h0, h0]
    | succ n ih =>
      intro x
      by_cases hx : x = T
      · rw [hx, hA]
        simp only [hA, mul_one]
        have hb := Finset.sum_pow_mul_eq_add_pow p (1-p) (Finset.range (n+1))
        rw [Finset.card_range, add_sub_cancel, one_pow] at hb
        rw [hb]
      · rw [hs, if_neg hx, ih x, ih (x+1), ih (x-1), Finset.range_add_one,
          Finset.sum_powerset_insert Finset.notMem_range_self]
        have e1 : ∀ t ∈ (Finset.range n).powerset,
            p^t.card * (1-p)^(n+1-t.card) * hit 1 (q/p) T t.card x =
            p^t.card * (1-p)^(n-t.card+1) * hit 1 (q/p) T t.card x := by
          intro t ht
          have hc : t.card ≤ n := by
            have := Finset.card_le_card (Finset.mem_powerset.mp ht)
            rwa [Finset.card_range] at this
          have he : n+1-t.card = n-t.card+1 := by omega
          rw [he]
        have e2 : ∀ t ∈ (Finset.range n).powerset,
            p^(insert n t).card * (1-p)^(n+1-(insert n t).card) * hit 1 (q/p) T (insert n t).card x =
            p^(t.card+1) * (1-p)^(n-t.card) * ((1-1) * hit 1 (q/p) T t.card x
              + ((1+q/p)/2) * hit 1 (q/p) T t.card (x+1)
              + ((1-q/p)/2) * hit 1 (q/p) T t.card (x-1)) := by
          intro t ht
          have hn : n ∉ t := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hn, Nat.add_sub_add_right, hs, if_neg hx]
        rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        linear_combination ((1-p)^(n-t.card) * (hit 1 (q/p) T t.card (x-1)
          - hit 1 (q/p) T t.card (x+1)) / 2) * key t.card
  exact main n 0
