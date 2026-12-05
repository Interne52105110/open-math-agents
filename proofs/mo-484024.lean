import OMAStatements.S_mo_484024
import Mathlib

/-!
This is Roth's theorem as proved in Mathlib (via the corners theorem):
take N = cornersTheoremBound (ε / 3) and apply roth_3ap_theorem_nat.
-/

theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro ε hε
  exact ⟨cornersTheoremBound (ε / 3), fun _ hn A hA hAε =>
    roth_3ap_theorem_nat ε hε hn A hA hAε⟩
