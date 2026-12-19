import OMAStatements.S_mo_436400
import Mathlib

/-!
Surjectivity: frame the identity of `P` by the given arrow. For the fibers: in a groupoid the
first condition forces `f = inv a.hom ≫ b.hom`, and the second condition then says exactly
that the two frames agree. The fiber statement is first proved for plain morphisms of `C`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_436400.main := by
  intro C D _ _ F x P
  have key : ∀ (Ya Yb : C) (ha : P ⟶ Ya) (hb : P ⟶ Yb) (ka : F.obj Ya ⟶ x) (kb : F.obj Yb ⟶ x),
      (F.map ha ≫ ka = F.map hb ≫ kb ↔
        ∃! f : Ya ⟶ Yb, ha ≫ f = hb ∧ F.map f ≫ kb = ka) := by
    intro Ya Yb ha hb ka kb
    constructor
    · intro h
      refine ⟨inv ha ≫ hb, ⟨by simp, ?_⟩, ?_⟩
      · rw [F.map_comp, F.map_inv, Category.assoc, IsIso.inv_comp_eq]
        exact h.symm
      · rintro f ⟨hf, -⟩
        rw [IsIso.eq_inv_comp]
        exact hf
    · rintro ⟨f, ⟨hf1, hf2⟩, -⟩
      rw [← hf2, ← hf1, F.map_comp, Category.assoc]
  constructor
  · intro g
    refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk g) (𝟙 P), ?_⟩
    change F.map (𝟙 P) ≫ g = g
    simp
  · intro a b
    exact key _ _ a.hom b.hom a.right.hom b.right.hom
