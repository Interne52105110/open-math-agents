import OMAStatements.S_mo_309838
import Mathlib

/-!
This is Burnside's lemma, which Mathlib proves by exhibiting a bijection between the pairs of a
group element and a point it fixes and the pairs of an orbit and a group element. The statement
here uses the same finiteness instances as the Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309838.main := by
  intro G X _ _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
