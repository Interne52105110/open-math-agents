import OMAStatements.S_mo_413591
import Mathlib

/-! A right adjoint preserves all limits, in particular all products. -/

theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D _ _ fStar fSharp adj ι
  exact adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
