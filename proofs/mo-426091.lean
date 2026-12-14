import OMAStatements.S_mo_426091
import Mathlib

/-!
Classically, cotransitivity makes the weak order transitive and
irreflexivity makes it total. Conditional selection gives both lattice
operations, contradicting the asserted extension for the rationals.
-/

open OMA.S_mo_426091 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  classical
  have latt (K : Type) [CommRing K] (r : FieldOrder K) : Nonempty (LatticeOps r) := by
    have tr {a b c : K} (h : r.le a b) (k : r.le b c) : r.le a c :=
      fun e => (r.cotrans e b).elim k h
    refine ⟨⟨fun a b => if r.le a b then a else b,
      fun a b => if r.le a b then b else a, ?_, ?_⟩⟩
    · intro a b z
      split
      · rename_i h
        exact ⟨fun k => ⟨k, tr k h⟩, And.left⟩
      · rename_i h
        have e : r.le b a := fun k => r.irrefl a (r.trans k (Classical.byContradiction h))
        exact ⟨fun k => ⟨tr k e, k⟩, And.right⟩
    · intro a b z
      split
      · rename_i h
        exact ⟨fun k => ⟨tr h k, k⟩, And.right⟩
      · rename_i h
        have e : r.le b a := fun k => r.irrefl a (r.trans k (Classical.byContradiction h))
        exact ⟨fun k => ⟨k, tr e k⟩, And.left⟩
  let r : FieldOrder ℚ :=
    { lt := (· < ·)
      irrefl := lt_irrefl
      trans := fun h k => lt_trans h k
      cotrans := fun h x => (lt_or_ge _ x).imp_right fun k => lt_of_le_of_lt k h
      tight := fun h k => le_antisymm (le_of_not_gt k) (le_of_not_gt h)
      zero_lt_one := zero_lt_one
      add_pos := fun h k => add_pos h k
      mul_pos := fun h k => mul_pos h k
      inverse := fun a h => ⟨a⁻¹, mul_inv_cancel₀ (h.elim ne_of_lt ne_of_gt)⟩ }
  intro H
  obtain ⟨s, _, _, hs⟩ := H.1 ℚ r (latt ℚ r)
  exact hs (latt _ s)
