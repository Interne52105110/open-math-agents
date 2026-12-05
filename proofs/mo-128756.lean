import OMAStatements.S_mo_128756
import Mathlib

/-!
This is the Ellis-Numakura lemma, which is in Mathlib: a nonempty compact Hausdorff semigroup
in which right multiplication is continuous has an idempotent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128756.main := by
  intro M _ _ _ _ _ h
  exact exists_idempotent_of_compact_t2_of_continuous_mul_left h
