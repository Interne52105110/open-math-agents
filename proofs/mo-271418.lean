import OMAStatements.S_mo_271418
import Mathlib

/-!
Linear inequalities give the partition and rotated inclusion.
Apply additivity and monotonicity to squeeze both measures to zero.
-/

open OMA.S_mo_271418 in
theorem OMA.solution : type_of% @OMA.S_mo_271418.main := by
  intro K _ _ _ _ _ _ μ
  have a : ∀ u v : K, P u v ↔ B u v ∨ TP u v := by
    unfold TP B P
    grind
  have b : ∀ u v : K, ¬(B u v ∧ TP u v) := by
    unfold TP B P
    grind
  have c : ∀ u v : K, Q u v → RB u v := by
    unfold Q RB B
    grind
  refine ⟨a, b, c, ?_⟩
  intro add mono ht hr hq
  have := add a b
  have := mono c
  grind
