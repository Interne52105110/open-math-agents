import OMAStatements.S_mo_379804
import Mathlib

/-!
`unionStar` is the binary image of the union operation, so every claim is a general fact about
binary images: membership, commutativity and associativity inherited from the union,
distributivity over unions of families, and emptiness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379804.main := by
  intro α A B C
  refine ⟨fun X => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  · exact Set.image2_comm fun a b => Set.union_comm a b
  · exact Set.image2_assoc fun a b c => Set.union_assoc a b c
  · exact Set.image2_union_right
  · exact Set.image2_empty_right
  · exact Set.image2_empty_left
