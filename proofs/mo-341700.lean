import OMAStatements.S_mo_341700
import Mathlib

/-!
Expand both derivations by the product rule and collect terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341700.main := by
  intro k _ K _ _ u v
  constructor <;> intro a b c <;> simp only [Derivation.leibniz, smul_eq_mul] <;> ring
