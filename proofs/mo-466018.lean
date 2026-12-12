import OMAStatements.S_mo_466018
import Mathlib

/-!
Use the generator of the maximal ideal and the residue equivalence induced by reduction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p _
  exact ⟨PadicInt.maximalIdeal_eq_span_p, ⟨PadicInt.residueField⟩⟩
