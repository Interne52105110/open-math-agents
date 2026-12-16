import OMAStatements.S_mo_353214
import Mathlib

/-!
The two sections coincide after localization. Thus the identity factors
through the terminal object. Induction on localized arrows shows that
the terminal projection still gives the unique map back.
-/

open OMA.S_mo_353214 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  have iso : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) :=
    Localization.inverts W.Q W _ hw
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    apply (cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X))).mp
    rw [← W.Q.map_comp, ← W.Q.map_comp, prod.lift_fst, prod.lift_fst]
  have hid : 𝟙 (W.Q.obj X) = W.Q.map (terminal.from X) ≫ W.Q.map a := by
    rw [← W.Q.map_comp, ← h₁, W.Q.map_comp, ← hs, ← W.Q.map_comp, h₀, W.Q.map_id]
  have back (g : StructuredArrow (W.Q.obj (⊤_ C)) W.Q) :
      g.hom ≫ W.Q.map (terminal.from g.right) = 𝟙 _ := by
    refine Localization.induction_structuredArrow W.Q W
      (fun t : StructuredArrow (W.Q.obj (⊤_ C)) W.Q =>
        t.hom ≫ W.Q.map (terminal.from t.right) = 𝟙 _) ?_ ?_ ?_ g
    · change 𝟙 _ ≫ W.Q.map (terminal.from (⊤_ C)) = 𝟙 _
      rw [terminal.hom_ext (terminal.from (⊤_ C)) (𝟙 _), W.Q.map_id, Category.id_comp]
    · intro A B f φ h
      change (φ ≫ W.Q.map f) ≫ W.Q.map (terminal.from B) = 𝟙 _
      rw [Category.assoc, ← W.Q.map_comp, terminal.hom_ext (f ≫ terminal.from B) (terminal.from A)]
      exact h
    · intro A B w hw' φ h
      change (φ ≫ (Localization.isoOfHom W.Q W w hw').inv) ≫ W.Q.map (terminal.from A) = 𝟙 _
      rw [terminal.hom_ext (terminal.from A) (w ≫ terminal.from B), W.Q.map_comp]
      change (φ ≫ (Localization.isoOfHom W.Q W w hw').inv) ≫
        (Localization.isoOfHom W.Q W w hw').hom ≫ W.Q.map (terminal.from B) = 𝟙 _
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact h
  refine ⟨⟨⟨W.Q.map a ≫ e.inv⟩, ?_⟩⟩
  intro f
  apply (cancel_mono e.hom).mp
  change f ≫ e.hom = (W.Q.map a ≫ e.inv) ≫ e.hom
  have hb : (f ≫ e.hom) ≫ W.Q.map (terminal.from X) = 𝟙 _ :=
    back (StructuredArrow.mk (f ≫ e.hom))
  rw [Category.assoc (W.Q.map a), e.inv_hom_id, Category.comp_id,
    ← Category.comp_id (f ≫ e.hom), hid, ← Category.assoc (f ≫ e.hom), hb, Category.id_comp]
