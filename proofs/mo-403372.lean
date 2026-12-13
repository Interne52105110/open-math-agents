import OMAStatements.S_mo_403372
import Mathlib

/-!
Use the Chinese remainder equivalence to count the two coordinates independently.
In each coordinate the excluded pair has cardinality two.
-/

open OMA.S_mo_403372 in
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  calc
    _ = ((univ \ {a, b}) ×ˢ (univ \ {c, d})).card := by
      apply card_equiv (ZMod.chineseRemainder hpq).toEquiv
      intro i
      simp [survivors, and_assoc]
    _ = _ := by
      rw [card_product, card_sdiff_of_subset (subset_univ _),
        card_sdiff_of_subset (subset_univ _), card_pair_eq_two_iff.mpr hab,
        card_pair_eq_two_iff.mpr hcd, card_univ, card_univ, ZMod.card, ZMod.card]
