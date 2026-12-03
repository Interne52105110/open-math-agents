import OMAStatements.S_mo_390798
import Mathlib

/-!
Trivial cofibrations are the left lifting class of fibrations, hence stable under cobase
change (a Mathlib instance). The map `coprod.map i (𝟙 X)` is the cobase change of `i` along
`coprod.inl` (the pushout square `IsPushout.of_coprod_inl_with_id`).
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  refine ⟨fun h hi => MorphismProperty.of_isPushout h hi, fun i X hi => ?_⟩
  exact MorphismProperty.of_isPushout (IsPushout.of_coprod_inl_with_id i X) hi
