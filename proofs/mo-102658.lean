import OMAStatements.S_mo_102658
import Mathlib

/-!
Induct on the forest to bound its leaves by the weight times the branching factor to the depth.
Sum this bound over the initial segment.
-/

open OMA.S_mo_102658 in
theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hf
  have bound : ∀ m a k, Forest (R+1) m a k → k ≤ a * (R+1)^m := by
    intro m a k h
    induction h with
    | empty => exact Nat.zero_le _
    | leaf m δ hδ => exact Nat.succ_le_of_lt (by positivity)
    | split _ _ ih jh =>
      rw [add_mul]
      exact Nat.add_le_add ih jh
    | cut h _ ih =>
      exact ih.trans ((Nat.mul_le_mul_right _ h).trans_eq (by ring))
  have aux : ∀ j, j ≤ n → total f j ≤ j * (R+1)^(q*(N-q)) := by
    intro j
    induction j with
    | zero => simp [total]
    | succ j ih =>
      intro hj
      rw [total, Nat.succ_mul]
      apply Nat.add_le_add (ih (by omega))
      simpa using bound _ _ _ (hf j hj)
  exact hc.trans ((aux n le_rfl).trans (Nat.mul_le_mul_right _ hn))
