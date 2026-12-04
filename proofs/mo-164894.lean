import OMAStatements.S_mo_164894
import Mathlib

/-!
Split monos and split epis form a weak factorization system in an additive category.
Factor f as X → X ⊞ Y → Y via (𝟙, f) and the second projection. A split mono i (retraction r)
lifts against a split epi p (section s) with d = r ≫ a + (b - r ≫ a ≫ p) ≫ s. Conversely,
lifting against A → 0 (resp. 0 → Y) produces a retraction (resp. a section).
-/

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.solution : type_of% @OMA.S_mo_164894.main := by
  intro C _ _ _ _
  have key : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) (r : B ⟶ A) (s : Y ⟶ X),
      i ≫ r = 𝟙 A → s ≫ p = 𝟙 Y → OMA.S_mo_164894.Lifts i p := by
    intro A B X Y i p r s hr hs a b h
    refine ⟨r ≫ a + (b - r ≫ a ≫ p) ≫ s, ?_, ?_⟩
    · have e1 : i ≫ (r ≫ a + (b - r ≫ a ≫ p) ≫ s)
          = (i ≫ r) ≫ a + (i ≫ b - (i ≫ r) ≫ a ≫ p) ≫ s := by
        simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp,
          Category.assoc]
      rw [e1, hr, Category.id_comp, Category.id_comp, ← h, sub_self, zero_comp, add_zero]
    · have e2 : (r ≫ a + (b - r ≫ a ≫ p) ≫ s) ≫ p
          = r ≫ a ≫ p + (b - r ≫ a ≫ p) ≫ (s ≫ p) := by
        simp only [Preadditive.add_comp, Category.assoc]
      rw [e2, hs, Category.comp_id]
      abel
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    exact ⟨X ⊞ Y, biprod.lift (𝟙 X) f, biprod.snd, ⟨biprod.fst, biprod.lift_fst _ _⟩,
      ⟨biprod.inr, biprod.inr_snd⟩, biprod.lift_snd _ _⟩
  · intro A B i
    constructor
    · rintro ⟨r, hr⟩ X Y p ⟨s, hs⟩
      exact key i p r s hr hs
    · intro h
      obtain ⟨d, hd, -⟩ := h A 0 (0 : A ⟶ 0) ⟨0, (isZero_zero C).eq_of_src _ _⟩
        (𝟙 A) 0 ((isZero_zero C).eq_of_tgt _ _)
      exact ⟨d, hd⟩
  · intro X Y p
    constructor
    · rintro ⟨s, hs⟩ A B i ⟨r, hr⟩
      exact key i p r s hr hs
    · intro h
      obtain ⟨d, -, hd⟩ := h 0 Y (0 : 0 ⟶ Y) ⟨0, (isZero_zero C).eq_of_src _ _⟩
        (0 : 0 ⟶ X) (𝟙 Y) ((isZero_zero C).eq_of_src _ _)
      exact ⟨d, hd⟩
