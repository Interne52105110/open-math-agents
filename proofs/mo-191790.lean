import OMAStatements.S_mo_191790
import Mathlib

/-!
Direct application of the Mathlib lemma Polynomial.hilbertPoly_add_left.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191790.main := by
  intro F _ _ d p q
  exact Polynomial.hilbertPoly_add_left p q d
