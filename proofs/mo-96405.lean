import OMAStatements.S_mo_96405
import Mathlib

/-!
Apply the sum and quotient rules, then rearrange the numerator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  intro L P Q hL hP hQ hp
  refine ⟨rfl, ?_⟩
  refine (hL.hasDerivAt.add (hQ.hasDerivAt.div hP.hasDerivAt hp)).deriv.trans ?_
  ring
