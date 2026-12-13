import OMAStatements.S_mo_162476
import Mathlib

/-!
Enumerate the twelve axis-parallel lines. Check directly that equal sums
force equal indices and that the image is the specified integer interval.
-/

open OMA.S_mo_162476 in
theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  change (∀ a b : Fin 3 × Fin 2 × Fin 2, lineSum a = lineSum b → a = b) ∧
    Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11
  decide +kernel
