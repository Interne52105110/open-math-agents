import OMAStatements.S_mo_56267
import Mathlib

/-!
Factor each cardinality through kernel and image. Rank-nullity gives the additive version.
-/

open OMA.S_mo_56267 in
theorem OMA.solution : type_of% @OMA.S_mo_56267.main := by
  constructor
  · intro A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f ha hb hc hd he hf
    have card {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (g : X →+ Y) :
        Nat.card X = Nat.card g.range * Nat.card g.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]
    rw [card a, card b, card c, card d, card e, card f, ha, hb, hc, hd, he, hf]
    ac_rfl
  · intro k _ A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f ha hb hc hd he hf
    rw [← a.finrank_range_add_finrank_ker, ← b.finrank_range_add_finrank_ker,
      ← c.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker,
      ← e.finrank_range_add_finrank_ker, ← f.finrank_range_add_finrank_ker,
      ha, hb, hc, hd, he, hf]
    ac_rfl
