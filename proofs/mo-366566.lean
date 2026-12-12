import OMAStatements.S_mo_366566
import Mathlib

/-!
Induction gives P at each numeral. A second induction handles everything below it.
-/

open OMA.S_mo_366566 in
theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M z s lt hz hs N P p step
  have hn (n : ℕ) : P (numeral z s n) := by
    induction n with
    | zero => exact p
    | succ n ih => exact step _ ih
  induction N with
  | zero => exact fun x h => (hz x h).elim
  | succ n ih =>
    intro x hx
    rcases (hs x (numeral z s n)).mp hx with h | rfl
    · exact ih x h
    · exact hn n
