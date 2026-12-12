import OMAStatements.S_mo_479330
import Mathlib

/-!
Adjunctions are determined by their units.
-/

theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G a b h
  have e : a = b := CategoryTheory.Adjunction.ext h
  exact ⟨congrArg (fun t => t.counit) e, e⟩
