import OMAStatements.S_mo_393347
import Mathlib

/-!
Use the canonical endomorphism equivalence. The identity monoid homomorphism induces a fully faithful functor whose image contains the unique object.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_393347.main := by
  refine ⟨fun M _ => ⟨SingleObj.toEnd M⟩, ?_⟩
  intro C _ _
  let F : SingleObj (End (default : C)) ⥤ C :=
    SingleObj.functor (MonoidHom.id (End (default : C)))
  have : F.Full := ⟨fun {_ _} f => ⟨f, rfl⟩⟩
  have : F.Faithful := ⟨fun {_ _} _ _ h => h⟩
  have : F.EssSurj := ⟨fun Y => ⟨SingleObj.star _, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence⟩
