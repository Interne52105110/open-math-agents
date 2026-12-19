import OMAStatements.S_mo_103196
import Mathlib

/-!
Over `F_2`, `f (X + 1) = X^(N+1) + X^N + X^4 + 1` and `g (X + 1) = X^(N+1) + X^N + X^5 + 1`
(the other terms cancel in pairs), so both products have weight at most `4`. For `N ≥ 6` the
exponents of `f` and `g` are distinct, so their weights are `5` and `6`. Thus `8 < 11`.
-/

open Polynomial OMA.S_mo_103196 in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  have wadd : ∀ p q : (ZMod 2)[X], weight (p + q) ≤ weight p + weight q := fun p q =>
    (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)
  have wpow : ∀ k : ℕ, weight (X ^ k : (ZMod 2)[X]) ≤ 1 := by
    intro k
    unfold weight
    rw [X_pow_eq_monomial]
    exact (Finset.card_le_card (support_monomial_subset k (1 : ZMod 2))).trans
      (Finset.card_singleton k).le
  have wone : weight (1 : (ZMod 2)[X]) ≤ 1 := by
    have h := wpow 0
    rwa [pow_zero] at h
  have w4 : ∀ a b c : ℕ, weight (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ≤ 4 := by
    intro a b c
    have h1 := wadd (X ^ a + X ^ b + X ^ c) 1
    have h2 := wadd (X ^ a + X ^ b) (X ^ c)
    have h3 := wadd (X ^ a) (X ^ b : (ZMod 2)[X])
    have h4 := wpow a
    have h5 := wpow b
    have h6 := wpow c
    have h7 := wone
    omega
  intro N hN
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hf : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
    unfold f
    linear_combination (X ^ 3 + X ^ 2 + X) * h2
  have hg : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
    unfold g
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
  have e4 : N ≠ 4 := by omega
  have e3 : N ≠ 3 := by omega
  have e2 : N ≠ 2 := by omega
  have e1 : 1 ≠ N := by omega
  have e0 : N ≠ 0 := by omega
  have hfs : ({N, 3, 2, 1, 0} : Finset ℕ) ⊆ (f N).support := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Polynomial.mem_support_iff]
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [f, coeff_X_pow, coeff_X, coeff_one, e3, e2, e0, e3.symm, e2.symm, e1, e0.symm]
  have hgs : ({N, 4, 3, 2, 1, 0} : Finset ℕ) ⊆ (g N).support := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Polynomial.mem_support_iff]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [g, coeff_X_pow, coeff_X, coeff_one, e4, e3, e2, e0, e4.symm, e3.symm, e2.symm,
        e1, e0.symm]
  have hf5 : 5 ≤ weight (f N) := by
    have hc : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    exact hc ▸ Finset.card_le_card hfs
  have hg6 : 6 ≤ weight (g N) := by
    have hc : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    exact hc ▸ Finset.card_le_card hgs
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
    simp [coeff_X, coeff_one] at h1
  · rw [hf, hg]
    have h3 := w4 (N + 1) N 4
    have h4 := w4 (N + 1) N 5
    omega
