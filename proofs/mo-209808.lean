import OMAStatements.S_mo_209808
import Mathlib

/-!
Restrict parameters of each arc to the least elementary substructure.
Equality of types is an equivalence relation, and the least model itself witnesses the converse.
-/

open OMA.S_mo_209808 in
theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M _ A M₀ hA hmin
  have eqv : ∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b ↔
      SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y h =>
        obtain ⟨N, hn, ht⟩ := h
        intro k φ c
        exact ht k φ (fun i => ⟨(c i).val, hmin N hn (c i).property⟩)
      | refl => exact fun _ _ _ => Iff.rfl
      | symm _ _ _ ih => exact fun k φ c => (ih k φ c).symm
      | trans _ _ _ _ _ ih ij => exact fun k φ c => (ih k φ c).trans (ij k φ c)
    · exact fun h => .rel _ _ ⟨M₀, hA, h⟩
  exact ⟨eqv, fun a b => ⟨fun h => ⟨M₀, hA, (eqv a b).mp h⟩, .rel a b⟩⟩
