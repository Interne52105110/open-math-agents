import OMAStatements.S_mo_265791
import Mathlib

/-!
Adjoin the singleton in the algebraic case. In the Galois case
use the finite Galois closure of this same simple extension.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265791.main := by
  constructor
  · intro K L _ _ _ _ x
    exact ⟨IntermediateField.adjoin K {x},
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z),
      IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  · intro K L _ _ _ _ x
    let E := FiniteGaloisIntermediateField.adjoin K {x}
    exact ⟨E.toIntermediateField, E.finiteDimensional, E.isGalois,
      FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
