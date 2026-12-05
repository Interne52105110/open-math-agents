import OMAStatements.S_mo_271525
import Mathlib

/-!
By induction, tree p s h is the product of the linear factors C (p i) * X + C (1 - p i) for i in
Ico s (s + 2^h). Expanding that product over subsets gives the coefficient formula. The work bound
follows by induction from 2 (h+1)^2 + (h+1) ≤ 2 (h+2)^2.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_271525.main := by
  intro n p _ A
  have hprod : ∀ h s, OMA.S_mo_271525.tree p s h =
      ∏ i ∈ Finset.Ico s (s + 2 ^ h), (C (p i) * X + C (1 - p i)) := by
    intro h
    induction h with
    | zero =>
      intro s
      rw [OMA.S_mo_271525.tree, pow_zero, Nat.Ico_succ_singleton, Finset.prod_singleton]
    | succ h ih =>
      intro s
      have e : s + 2 ^ h + 2 ^ h = s + 2 ^ (h + 1) := by rw [pow_succ]; omega
      rw [OMA.S_mo_271525.tree, ih, ih, e,
        Finset.prod_Ico_consecutive (m := s) (n := s + 2 ^ h) (k := s + 2 ^ (h + 1)) _
          (Nat.le_add_right _ _) (by rw [← e]; exact Nat.le_add_right _ _)]
  have hexp : ∀ S : Finset ℕ, ∏ i ∈ S, (C (p i) * X + C (1 - p i)) =
      ∑ t ∈ S.powerset, C ((∏ i ∈ t, p i) * ∏ i ∈ S \ t, (1 - p i)) * X ^ t.card := by
    intro S
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, C_mul]
    ring
  have hw : ∀ m, OMA.S_mo_271525.work A m ≤ A * 2 ^ m * (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp [OMA.S_mo_271525.work]
    | succ h ih =>
      rw [OMA.S_mo_271525.work, pow_succ]
      have key : 2 * (h + 1) ^ 2 + (h + 1) ≤ 2 * (h + 1 + 1) ^ 2 := by nlinarith
      have := Nat.mul_le_mul_left (A * 2 ^ h) key
      nlinarith [ih]
  refine ⟨fun k => ?_, hw n⟩
  rw [hprod, zero_add, ← Finset.range_eq_Ico, hexp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_C_mul_X_pow]
