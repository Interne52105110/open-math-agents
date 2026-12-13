import OMAStatements.S_mse_4157573
import Mathlib

/-!
An odd square and every power of a number congruent to one
both have residue one modulo four.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hs : m ^ 2 % 4 = 1 := by
    have e : m = 2 * (m / 2) + 1 := by omega
    rw [show m ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 by
      linear_combination (m + 2 * (m / 2) + 1) * e]
    omega
  have hk : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih, hp]; norm_num
  have h : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, hs, hk]
    norm_num
  exact ⟨h, by omega⟩
