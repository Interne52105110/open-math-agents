import OMAStatements.S_mo_409060
import Mathlib

/-!
Mathlib's equivalence `grpTypeEquivalenceGrp` sends an internal group `A` to the group on `A.X`,
with underlying maps the morphisms themselves, so composing with the forgetful functor of `GrpCat`
is the forgetful functor of `Grp (Type u)` on the nose.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409060.main := by
  exact ⟨⟨grpTypeEquivalenceGrp, CategoryTheory.Iso.refl _⟩⟩
