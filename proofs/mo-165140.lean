import OMAStatements.S_mo_165140
import Mathlib

/-!
Convert the two parity sums into signs and use the four possible sign pairs in each basis block.
-/

open OMA.S_mo_165140 in
theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  have sx (a b : Bool) : sign (xor a b) = sign a * sign b := by
    cases a <;> cases b <;> decide
  have hp (l : Loop V) : localProduct D l =
      sign (parity (opposing D) l) * sign (parity (leaves D) l) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [localProduct, ih, parity, parity, sx, sx]
      ring
  have hq (l : Loop V) : localProduct D l = -sign (q D l) := by
    rw [hp, q, sx, sx, show sign true = -1 by decide]
    ring
  have pair (x y : Bool) : 1 - -sign x - -sign y - -sign x * -sign y =
      sign (x && y) * 2 := by cases x <;> cases y <;> decide
  induction cycles with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a,b⟩ := p
    rw [stateSum, hq, hq, pair, ih, arf, sx, List.length_cons, pow_succ]
    ring
