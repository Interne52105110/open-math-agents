import OMAStatements.S_mo_106442
import Mathlib

/-!
The statement is false. In the category of types with the cartesian monoidal structure, take
X = Bool and r the constant map to (true, true): both sides of the braid relation are the
constant map to ((true, true), true). Transporting r along the identity of Bool gives a map
sending (true, true) to (true, true), while transporting it along negation sends (true, true)
to (false, false).
-/

open CategoryTheory MonoidalCategory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  let r : (Bool ⊗ Bool : Type) ⟶ Bool ⊗ Bool := TypeCat.ofHom (fun _ => (true, true))
  have hr : OMA.S_mo_106442.BraidRelation r := rfl
  have hfg := h Type Bool r hr Bool (Iso.refl Bool) (Equiv.toIso (Equiv.mk not not
    Bool.not_not Bool.not_not))
  have h1 := types_congr_hom hfg (true, true)
  have h2 : ((true, true) : Bool × Bool) = (false, false) := h1
  simp at h2
