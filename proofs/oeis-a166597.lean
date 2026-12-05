import OMAStatements.S_oeis_a166597
import Mathlib

/-!
The statement is false: for p = 2, q = 3 the squared-log ratio is 1 / (log 2)^2 > 1,
while 72 / (log 31397)^2 < 1 since log 31397 > 14 log 2 > 9.7.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166597.main) := by
  intro hm
  have hg : OMA.S_oeis_a166597.Gap 2 3 := by
    unfold OMA.S_oeis_a166597.Gap
    exact ⟨Nat.prime_two, Nat.prime_three, by norm_num, fun r _ h2 => absurd h2 (by omega)⟩
  have h := (hm.2.2 2 3 (by norm_num) hg).2
  have e : ((3 - 2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ 2 = 1 / (Real.log 2) ^ 2 := by
    norm_num
  rw [e] at h
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have ha : 0 < Real.log 2 := by linarith
  have hp : Real.log ((2 : ℝ) ^ 14) = 14 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hL : Real.log ((2 : ℝ) ^ 14) < Real.log 31397 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [hp] at hL
  have hb : 0 < Real.log 31397 := by linarith
  rw [div_le_div_iff₀ (pow_pos ha 2) (pow_pos hb 2)] at h
  nlinarith
