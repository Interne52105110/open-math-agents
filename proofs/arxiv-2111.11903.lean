import OMAStatements.S_arxiv_2111_11903
import Mathlib

/-!
Write `B` for the Catalan series and `a k m` for the coefficient of `z ^ m` in `B ^ k`. We
prove `(2 m + k) a k m = k binom (2 m + k) m` for all `k` and `m` by two-step induction on `k`.
The cases `k = 0, 1` are the constant series and the closed formula for Catalan numbers. The
functional equation `B = 1 + z B ^ 2` gives `B ^ (k + 1) = B ^ k + z B ^ (k + 2)`, hence
`a (k + 2) m = a (k + 1) (m + 1) - a k (m + 1)`, and the induction step is then a binomial
identity. The statement is the case `k = 2 l`, `m = n - l`.
-/

private lemma arxiv_2111_11903_rec (k m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.catalanSeries ^ (k + 1)) =
      PowerSeries.coeff (m + 1) (PowerSeries.catalanSeries ^ k) +
        PowerSeries.coeff m (PowerSeries.catalanSeries ^ (k + 2)) := by
  have hB : PowerSeries.catalanSeries ^ (k + 1) =
      PowerSeries.catalanSeries ^ (k + 2) * PowerSeries.X + PowerSeries.catalanSeries ^ k := by
    calc PowerSeries.catalanSeries ^ (k + 1)
        = PowerSeries.catalanSeries ^ k * PowerSeries.catalanSeries := pow_succ _ _
      _ = PowerSeries.catalanSeries ^ k *
          (PowerSeries.catalanSeries ^ 2 * PowerSeries.X + 1) := by
          rw [PowerSeries.catalanSeries_sq_mul_X_add_one]
      _ = PowerSeries.catalanSeries ^ (k + 2) * PowerSeries.X +
          PowerSeries.catalanSeries ^ k := by ring
  rw [hB, map_add, PowerSeries.coeff_succ_mul_X]
  exact add_comm _ _

private lemma arxiv_2111_11903_claim (k : ℕ) : ∀ m : ℕ,
    (2 * m + k) * PowerSeries.coeff m (PowerSeries.catalanSeries ^ k) =
      k * (2 * m + k).choose m := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one, zero_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [if_neg hm.ne', mul_zero]
  | one =>
    intro m
    rw [pow_one, PowerSeries.catalanSeries_coeff, one_mul]
    have h1 : (m + 1) * catalan m = (2 * m).choose m := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    have h2 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
      rw [← Nat.choose_symm_half]
      exact Nat.add_one_mul_choose_eq (2 * m) m
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    calc (m + 1) * ((2 * m + 1) * catalan m)
        = (2 * m + 1) * ((m + 1) * catalan m) := by ring
      _ = (2 * m + 1) * (2 * m).choose m := by rw [h1]
      _ = (2 * m + 1).choose m * (m + 1) := h2
      _ = (m + 1) * (2 * m + 1).choose m := by ring
  | more k ih0 ih1 =>
    intro m
    have hrec := arxiv_2111_11903_rec k m
    have h0 := ih0 (m + 1)
    have h1 := ih1 (m + 1)
    have e0 : 2 * (m + 1) + k = 2 * m + k + 2 := by ring
    have e1 : 2 * (m + 1) + (k + 1) = 2 * m + k + 2 + 1 := by ring
    have e2 : 2 * m + (k + 2) = 2 * m + k + 2 := by ring
    have E4 := Nat.choose_succ_right_eq (2 * m + k + 2) m
    have e4 : 2 * m + k + 2 - m = m + k + 2 := by omega
    rw [e0] at h0
    rw [e1, Nat.choose_succ_succ'] at h1
    rw [e4] at E4
    rw [e2]
    generalize PowerSeries.coeff (m + 1) (PowerSeries.catalanSeries ^ k) = x at h0 hrec
    generalize PowerSeries.coeff (m + 1) (PowerSeries.catalanSeries ^ (k + 1)) = y at h1 hrec
    generalize PowerSeries.coeff m (PowerSeries.catalanSeries ^ (k + 2)) = z at hrec ⊢
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + k + 2 + 1)
    zify at h0 h1 hrec E4 ⊢
    linear_combination (2 * (m : ℤ) + k + 2) * h1 - (2 * (m : ℤ) + k + 2 + 1) * h0 -
      (2 * (m : ℤ) + k + 2) * (2 * (m : ℤ) + k + 2 + 1) * hrec + 2 * E4

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l hln
  have h := arxiv_2111_11903_claim (2 * l) (n - l)
  have e : 2 * (n - l) + 2 * l = 2 * n := by omega
  rw [e] at h
  exact h
