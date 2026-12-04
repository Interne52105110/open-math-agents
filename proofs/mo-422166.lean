import OMAStatements.S_mo_422166
import Mathlib

/-!
First part: the category laws of the given structure follow from those of the target, because the
map on morphisms is injective and respects identities and composition. Second part: this is the
induced monoidal structure of Mathlib (`CategoryTheory.Monoidal.induced`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  refine ⟨?_, ?_⟩
  · intro C _ D instD obj map hinj hid hcomp
    exact ⟨{ instD with
      id_comp := fun f => hinj _ _ (by rw [hcomp, hid, CategoryTheory.Category.id_comp])
      comp_id := fun f => hinj _ _ (by rw [hcomp, hid, CategoryTheory.Category.comp_id])
      assoc := fun f g h => hinj _ _ (by simp only [hcomp, CategoryTheory.Category.assoc]) }⟩
  · intro C _ _ D _ _ F _ fData
    exact ⟨CategoryTheory.Monoidal.induced F fData⟩
