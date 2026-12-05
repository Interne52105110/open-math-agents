import OMAStatements.S_mo_184377
import Mathlib

/-!
Induction on k: every term of the recurrence for P (k+1) has a factor P k, which is zero
by the induction hypothesis, so P (k+1) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P h0 hrec k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hrec k, ih]
    simp
