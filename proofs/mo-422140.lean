import OMAStatements.S_mo_422140
import Mathlib

/-!
Use the canonical equivalence for a terminal slice. The product cone
is limiting as a pullback since the compatibility equation is automatic.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_422140.main := by
  intro C _ T h
  refine ⟨⟨Over.equivalenceOfIsTerminal h⟩, ?_⟩
  intro _ X Y f g
  exact IsPullback.of_isLimit (isPullbackOfIsTerminalIsProduct f g
    Limits.prod.fst Limits.prod.snd h (prodIsProd X Y))
