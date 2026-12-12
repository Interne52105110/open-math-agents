import OMAStatements.S_mo_247606
import Mathlib

/-!
Use the nerve adjunction and preservation of limits by right adjoints.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_247606.main := by
  refine ⟨⟨nerveAdjunction⟩, ⟨nerveFunctor.fullyfaithful⟩,
    nerveAdjunction.rightAdjoint_preservesLimits, ?_⟩
  rintro C _ D _ L R ⟨adj⟩
  exact adj.rightAdjoint_preservesLimits
