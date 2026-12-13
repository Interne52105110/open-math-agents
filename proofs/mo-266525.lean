import OMAStatements.S_mo_266525
import Mathlib

/-!
Shift both Gamma factors by one and clear denominators.
The resulting recurrence telescopes from the half-integer initial value.
-/

open OMA.S_mo_266525 in
theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have recA (n : ℕ) (hn : 1 ≤ n) :
      4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : (0 : ℝ) < n + 1 / 2 := by positivity
    have hg := Real.Gamma_pos_of_pos hq
    unfold a
    rw [Nat.cast_add, Nat.cast_one, add_right_comm (n : ℝ) 1 (1 / 2),
      Real.Gamma_add_one hp.ne', Real.Gamma_add_one hq.ne']
    field_simp
    ring
  refine ⟨recA, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, a, Nat.cast_one,
      add_comm (1 : ℝ) (1 / 2), Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.Gamma_one, Real.Gamma_one_half_eq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  | succ n hn ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one, recA n hn]
    ring
