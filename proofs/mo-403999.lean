import OMAStatements.S_mo_403999
import Mathlib

/-!
For an ind-object `X` indexed by a directed preorder the identity is `i ↦ [i, X.map (le_refl i)]`;
for a strict ind-object it is `i ↦ [j, X.map (i < j)]` for a chosen `j > i`. Both unit laws follow
from the compatibility of morphisms and from `map_comp`, working with representatives of the
colimit classes. The pro versions are the opposite categories of the ind versions of `C.op`, so
the same identities work with the two unit laws exchanged.
-/

open OMA.S_mo_403999 in
theorem OMA.solution : type_of% @OMA.S_mo_403999.main := by
  intro C
  have key1 : ∀ D : SemiCat, D = C ∨ D = C.op → HasIdentities (indSemiCat D) := by
    intro D _
    have ext : ∀ {X Y : IndObj D} (f g : IndHom X Y), f.app = g.app → f = g := by
      intro X Y f g h
      obtain ⟨a, ca⟩ := f
      obtain ⟨b, cb⟩ := g
      have h' : a = b := h
      subst h'
      rfl
    have idc : ∀ (X : IndObj D) {i₁ i₂ : X.idx.Idx} (h : X.idx.le i₁ i₂),
        indPrecomp (X.map h)
          (Quot.mk (IndColimRel X (X.obj i₂)) ⟨i₂, X.map (X.idx.le_refl i₂)⟩) =
        Quot.mk (IndColimRel X (X.obj i₁)) ⟨i₁, X.map (X.idx.le_refl i₁)⟩ := by
      intro X i₁ i₂ h
      refine Quot.sound ⟨i₂, X.idx.le_refl i₂, h, ?_⟩
      show D.comp (D.comp (X.map h) (X.map (X.idx.le_refl i₂))) (X.map (X.idx.le_refl i₂)) =
        D.comp (X.map (X.idx.le_refl i₁)) (X.map h)
      exact (congrArg (fun t => D.comp t (X.map (X.idx.le_refl i₂)))
        (X.map_comp h (X.idx.le_refl i₂))).trans
        ((X.map_comp _ _).trans (X.map_comp (X.idx.le_refl i₁) h).symm)
    refine ⟨fun X : IndObj D =>
      (⟨fun i => Quot.mk (IndColimRel X (X.obj i)) ⟨i, X.map (X.idx.le_refl i)⟩,
        fun h => idc X h⟩ : IndHom X X), ?_, ?_⟩
    · intro (X : IndObj D) (Y : IndObj D) (f : IndHom X Y)
      exact ext _ _ (funext fun i => f.compat (X.idx.le_refl i))
    · intro (X : IndObj D) (Y : IndObj D) (f : IndHom X Y)
      refine ext _ _ (funext fun i => ?_)
      obtain ⟨p, hp⟩ := Quot.exists_rep (f.app i)
      show Quot.lift _ _ (f.app i) = f.app i
      rw [← hp]
      exact Quot.sound ⟨p.1, Y.idx.le_refl p.1, Y.idx.le_refl p.1,
        (D.assoc p.2 (Y.map (Y.idx.le_refl p.1)) (Y.map (Y.idx.le_refl p.1))).trans
          (congrArg (D.comp p.2) (Y.map_comp (Y.idx.le_refl p.1) (Y.idx.le_refl p.1)))⟩
  have key2 : ∀ D : SemiCat, D = C ∨ D = C.op → HasIdentities (strictIndSemiCat D) := by
    intro D _
    have ext : ∀ {X Y : StrictIndObj D} (f g : StrictIndHom X Y), f.app = g.app → f = g := by
      intro X Y f g h
      obtain ⟨a, ca⟩ := f
      obtain ⟨b, cb⟩ := g
      have h' : a = b := h
      subst h'
      rfl
    have nx : ∀ (X : StrictIndObj D) (i : X.idx.Idx), ∃ j, X.idx.lt i j :=
      fun X i => (X.idx.directed i i).imp fun _ hk => hk.1
    have idc : ∀ (X : StrictIndObj D) {i₁ i₂ : X.idx.Idx} (h : X.idx.lt i₁ i₂),
        strictPrecomp (X.map h)
          (Quot.mk (StrictColimRel X (X.obj i₂))
            ⟨Classical.choose (nx X i₂), X.map (Classical.choose_spec (nx X i₂))⟩) =
        Quot.mk (StrictColimRel X (X.obj i₁))
          ⟨Classical.choose (nx X i₁), X.map (Classical.choose_spec (nx X i₁))⟩ := by
      intro X i₁ i₂ h
      obtain ⟨k, hk1, hk2⟩ :=
        X.idx.directed (Classical.choose (nx X i₂)) (Classical.choose (nx X i₁))
      refine Quot.sound ⟨k, hk1, hk2, ?_⟩
      show D.comp (D.comp (X.map h) (X.map (Classical.choose_spec (nx X i₂)))) (X.map hk1) =
        D.comp (X.map (Classical.choose_spec (nx X i₁))) (X.map hk2)
      exact (congrArg (fun t => D.comp t (X.map hk1))
        (X.map_comp h (Classical.choose_spec (nx X i₂)))).trans
        ((X.map_comp _ hk1).trans (X.map_comp (Classical.choose_spec (nx X i₁)) hk2).symm)
    refine ⟨fun X : StrictIndObj D =>
      (⟨fun i => Quot.mk (StrictColimRel X (X.obj i))
          ⟨Classical.choose (nx X i), X.map (Classical.choose_spec (nx X i))⟩,
        fun h => idc X h⟩ : StrictIndHom X X), ?_, ?_⟩
    · intro (X : StrictIndObj D) (Y : StrictIndObj D) (f : StrictIndHom X Y)
      exact ext _ _ (funext fun i => f.compat (Classical.choose_spec (nx X i)))
    · intro (X : StrictIndObj D) (Y : StrictIndObj D) (f : StrictIndHom X Y)
      refine ext _ _ (funext fun i => ?_)
      obtain ⟨p, hp⟩ := Quot.exists_rep (f.app i)
      show Quot.lift _ _ (f.app i) = f.app i
      rw [← hp]
      obtain ⟨k, hk1, hk2⟩ := Y.idx.directed (Classical.choose (nx Y p.1)) p.1
      exact Quot.sound ⟨k, hk1, hk2,
        (D.assoc p.2 (Y.map (Classical.choose_spec (nx Y p.1))) (Y.map hk1)).trans
          (congrArg (D.comp p.2) (Y.map_comp (Classical.choose_spec (nx Y p.1)) hk1))⟩
  obtain ⟨i1, l1, r1⟩ := key1 C.op (Or.inr rfl)
  obtain ⟨i2, l2, r2⟩ := key2 C.op (Or.inr rfl)
  exact ⟨key1 C (Or.inl rfl), ⟨i1, fun f => r1 f, fun f => l1 f⟩,
    key2 C (Or.inl rfl), ⟨i2, fun f => r2 f, fun f => l2 f⟩⟩
