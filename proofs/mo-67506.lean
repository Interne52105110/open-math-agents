import OMAStatements.S_mo_67506
import Mathlib

/-!
Bound the Gaussian terms by a polynomial times a geometric sequence and use the positive term at index one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
      (Real.summable_pow_mul_exp_neg_nat_mul 2 (show 0 < Real.pi / y ^ 2 by positivity))
    intro n
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    rw [← neg_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)
  exact ⟨hs, mul_pos (by positivity) (hs.tsum_pos (fun i => by positivity) 1 (by positivity))⟩
