import OMAStatements.S_mo_303323
import Mathlib

/-!
Expand the Pluecker identity. A wrapped column gains a minus sign which reverses the minor.
-/

open OMA.S_mo_303323 in
theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  constructor
  · intro R _ A
    unfold minor2
    ring
  · intro n A h i j hij
    have hi : i.val < n := by omega
    by_cases hj : j.val < n
    · simp only [minor2, twistedShift, dif_pos hi, dif_pos hj]
      exact h ⟨i.val + 1, Nat.succ_lt_succ hi⟩ ⟨j.val + 1, Nat.succ_lt_succ hj⟩
        (Nat.succ_lt_succ hij)
    · have hp := h 0 ⟨i.val + 1, Nat.succ_lt_succ hi⟩ (Nat.succ_pos _)
      simp only [minor2, twistedShift, dif_pos hi, dif_neg hj]
      unfold minor2 at hp
      linarith
