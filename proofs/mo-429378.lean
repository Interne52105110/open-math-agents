import OMAStatements.S_mo_429378
import Mathlib

/-!
Roth's theorem in the natural numbers is in Mathlib (`roth_3ap_theorem_nat`), with the threshold
given by the corners theorem bound for ε / 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429378.main := by
  intro ε hε
  refine ⟨cornersTheoremBound (ε / 3), ?_⟩
  intro n hn A hAn hAε
  exact roth_3ap_theorem_nat ε hε hn A hAn hAε
