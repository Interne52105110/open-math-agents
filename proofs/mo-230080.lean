import OMAStatements.S_mo_230080
import Mathlib

/-!
Project a cone to the source neighborhoods by pairing each with the trivial
target neighborhood. Its second projection is constant since every stage
maps to the trivial pair. The identity stages give the pullback equation.
-/

set_option maxHeartbeats 600000 in
open OMA.S_mo_230080 AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_230080.main := by
  intro Z Y i _ xH yH hx hy y
  let p := lineProjection Y
  let t := yH.pt.fromSpecResidueField y
  let V := Neighborhood.trivial i
  let U := Neighborhood.trivial (inverseImage i p)
  let J (A : Neighborhood (inverseImage i p)) : Stages i p :=
    ⟨A, V, ⟨pullback.lift (f := V.map) (g := p) (A.map ≫ p) A.map (Category.comp_id _), pullback.lift_snd _ _ _, by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, baseChange, baseChangedNeighborhood]
        have e : A.sectionMap ≫ A.map = pullback.snd i p :=
          A.square.w.trans (Category.id_comp _)
        erw [pullback.lift_fst]
        change A.sectionMap ≫ A.map ≫ p = pullback.fst i p ≫ i
        rw [← Category.assoc, e, pullback.condition]
      · simp only [Category.assoc, baseChange, baseChangedNeighborhood, pullback.lift_snd]
        erw [pullback.lift_snd]
        exact A.square.w.trans (Category.id_comp _)⟩⟩
  have unique {A : Neighborhood (inverseImage i p)}
      (f g : A ⟶ (baseChange p).obj V) : f = g := by
    apply Neighborhood.Hom.ext
    apply pullback.hom_ext
    · have h (k : A ⟶ (baseChange p).obj V) :
          k.hom ≫ pullback.fst V.map p = A.map ≫ p := by
        have e : k.hom ≫ pullback.snd V.map p = A.map := k.commBase
        rw [← e, Category.assoc, ← pullback.condition]
        exact (congrArg (fun z => k.hom ≫ z) (Category.comp_id _)).symm
      exact (h f).trans (h g).symm
    · exact f.commBase.trans g.commBase.symm
  let arrow (j : Stages i p) (A : Neighborhood (inverseImage i p)) (f : j.left ⟶ A) :
      j ⟶ J A := ⟨f, Neighborhood.toTrivial _, unique _ _⟩
  let c := fiberCone xH hy t
  have factor (s : Cone (fiberStages (p := p) yH t)) :
      ∃! l : s.pt ⟶ c.pt, ∀ j, l ≫ c.π.app j = s.π.app j := by
    let a (j : Stages i p) := s.π.app j ≫ pullback.fst ((stageMap i p).app j) (t ≫ yH.π.app j.right)
    let b (j : Stages i p) := s.π.app j ≫ pullback.snd ((stageMap i p).app j) (t ≫ yH.π.app j.right)
    have ha {j k : Stages i p} (f : j ⟶ k) : a j ≫ f.left.hom = a k := by
      unfold a
      rw [← s.w f, Category.assoc]
      simp only [fiberStages, Category.assoc, pullback.lift_fst]
      rfl
    have hb (j : Stages i p) : b j = b (J U) := by
      unfold b
      rw [← s.w (arrow j U (Neighborhood.toTrivial _)), Category.assoc]
      simp only [fiberStages, pullback.lift_snd]
    let d : Cone (Neighborhood.forget (inverseImage i p)) :=
      { pt := s.pt
        π := { app := fun A => a (J A)
               naturality := by
                 intro A B f
                 erw [Functor.const_obj_map, Category.id_comp]
                 exact (ha (arrow (J A) B f)).symm } }
    have hd (j : Stages i p) : hx.lift d ≫ xH.π.app j.left = a j := by
      rw [hx.fac]
      exact (ha (arrow j j.left (𝟙 _))).symm.trans (Category.comp_id _)
    have eq : hx.lift d ≫ henselMap xH hy = b (J U) ≫ t := by
      apply hy.hom_ext
      intro W
      let j : Stages i p := ⟨(baseChange p).obj W, W, 𝟙 _⟩
      rw [Category.assoc, henselMap, hy.fac, Category.assoc, ← hb j]
      change hx.lift d ≫ xH.π.app j.left ≫ pullback.fst W.map p = _
      rw [← Category.assoc, hd]
      have e : (stageMap i p).app j = pullback.fst W.map p := Category.id_comp _
      rw [← e]
      unfold a b
      rw [Category.assoc, pullback.condition, Category.assoc]
    have cf (j : Stages i p) : c.π.app j ≫ pullback.fst ((stageMap i p).app j)
        (t ≫ yH.π.app j.right) = pullback.fst (henselMap xH hy) t ≫ xH.π.app j.left :=
      pullback.lift_fst _ _ _
    have cs (j : Stages i p) : c.π.app j ≫ pullback.snd ((stageMap i p).app j)
        (t ≫ yH.π.app j.right) = pullback.snd (henselMap xH hy) t :=
      pullback.lift_snd _ _ _
    let l := pullback.lift _ _ eq
    refine ⟨l, ?_, ?_⟩
    · intro j
      apply pullback.hom_ext
      · change (l ≫ c.π.app j) ≫ pullback.fst ((stageMap i p).app j) (t ≫ yH.π.app j.right) = a j
        unfold l
        erw [Category.assoc, cf, ← Category.assoc, pullback.lift_fst, hd]
      · change (l ≫ c.π.app j) ≫ pullback.snd ((stageMap i p).app j) (t ≫ yH.π.app j.right) = b j
        unfold l
        erw [Category.assoc, cs, pullback.lift_snd, hb j]
    · intro m hm
      apply pullback.hom_ext
      · unfold l
        erw [pullback.lift_fst]
        apply hx.hom_ext
        intro A
        erw [Category.assoc, hx.fac]
        change _ = a (J A)
        unfold a
        erw [← hm (J A), Category.assoc, cf]
        rfl
      · unfold l
        erw [pullback.lift_snd]
        unfold b
        erw [← hm (J U), Category.assoc, cs]
        rfl
  exact ⟨IsLimit.ofExistsUnique (t := c) factor⟩
