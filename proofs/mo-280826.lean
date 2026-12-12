import OMAStatements.S_mo_280826
import Mathlib

/-!
Use the faithful permutation action on the roots and the order of the symmetric group.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f hf
  classical
  have hs := SplittingField.splits f
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨hs⟩
  have h := Subgroup.card_dvd_of_injective (Gal.galActionHom f f.SplittingField)
    (Gal.galActionHom_injective f f.SplittingField)
  rwa [Nat.card_eq_fintype_card (α := Equiv.Perm _), Fintype.card_perm,
    card_rootSet_eq_natDegree hf hs] at h
