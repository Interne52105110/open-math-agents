import OMAStatements.S_mo_230380
import Mathlib

/-!
Lift the idempotent defined by a retract through the fully faithful functor. Its splitting maps give inverse isomorphisms after applying the functor.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ h
  have hs : F.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨r⟩⟩ := h Y
    obtain ⟨p, hp⟩ := F.map_surjective (r.r ≫ r.i)
    have hpp : p ≫ p = p := by
      apply F.map_injective
      rw [F.map_comp, hp, Category.assoc, ← Category.assoc r.i, r.retract, Category.id_comp]
    obtain ⟨Z, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p hpp
    have h₁ : F.map i ≫ F.map e = 𝟙 _ := by rw [← F.map_comp, hi, F.map_id]
    have h₂ : F.map e ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, he, hp]
    refine ⟨Z, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map e, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc r.r, ← h₂, Category.assoc, h₁,
        Category.comp_id, h₁]
    · rw [Category.assoc, ← Category.assoc (F.map e), h₂, Category.assoc, r.retract,
        Category.comp_id, r.retract]
  exact ⟨hs, {}⟩
