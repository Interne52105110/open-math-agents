import OMAStatements.S_mo_419890
import Mathlib

/-!
The class defined by the formula satisfies it, and two classes satisfying the same
characterisation have the same members. The pair law follows from the injectivity of ordered
pairs, and for sets the formula is the membership criterion of the product set.
-/

open OMA.S_mo_419890 in
theorem OMA.solution : type_of% @OMA.S_mo_419890.main := by
  refine ⟨fun A B => ⟨fun z => ∃ a, A a ∧ ∃ b, B b ∧ z = ZFSet.pair a b, fun z => Iff.rfl, ?_⟩,
    ?_, ?_⟩
  · intro C hC
    funext z
    exact propext (hC z)
  · intro A B a b
    constructor
    · rintro ⟨a', ha', b', hb', hab⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp hab
      rw [e1, e2]
      exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl⟩
  · intro s t z
    exact ZFSet.mem_prod.symm
