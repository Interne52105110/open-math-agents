import OMAStatements.S_mo_435600
import Mathlib

/-!
Injectivity of promotion: the data fields (fiber, reidx, resp. comp) are read back from the promoted
object, the other fields are proofs. Terminal object: every functor, natural transformation and
natural isomorphism into the one-point category is unique, since all objects and arrows are in PUnit.
Failure of local fullness: over the one-point base take the fiber to be the group Z/2 seen as a
one-object category (arrows Bool with xor); the central element true gives a modification of the
identity different from the identity one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  have hF : ∀ (D : OMA.S_mo_435600.SmallCat)
      (F G : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat), F = G := by
    intro D F G
    rcases F with ⟨o1, m1, a1, b1⟩
    rcases G with ⟨o2, m2, a2, b2⟩
    have ho : o1 = o2 := funext fun _ => rfl
    subst ho
    have hm : @m1 = @m2 := by
      funext X Y f
      rfl
    subst hm
    rfl
  have hNT : ∀ (D : OMA.S_mo_435600.SmallCat)
      (F G : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat)
      (a b : OMA.S_mo_435600.NatTrans F G), a = b := by
    intro D F G a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    have e : a1 = b1 := funext fun _ => rfl
    subst e
    rfl
  have hNI : ∀ (D : OMA.S_mo_435600.SmallCat)
      (F G : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat)
      (a b : OMA.S_mo_435600.NatIso F G), a = b := by
    intro D F G a b
    rcases a with ⟨h1, i1, p1, q1⟩
    rcases b with ⟨h2, i2, p2, q2⟩
    have e1 : h1 = h2 := hNT _ _ _ _ _
    have e2 : i1 = i2 := hNT _ _ _ _ _
    subst e1
    subst e2
    rfl
  have key : ∀ (C : OMA.S_mo_435600.SmallCat) (P Q : OMA.S_mo_435600.IndexedCat C), P = Q →
      HEq (@OMA.S_mo_435600.IndexedCat.reidx C P) (@OMA.S_mo_435600.IndexedCat.reidx C Q) := by
    intro C P Q e
    subst e
    exact HEq.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F₁ F₂ h
    rcases F₁ with ⟨f1, r1, i1, c1⟩
    rcases F₂ with ⟨f2, r2, i2, c2⟩
    have h1 : f1 = f2 := congrArg (fun P : OMA.S_mo_435600.IndexedCat C => P.fiber) h
    have h2 := key C _ _ h
    subst h1
    have h3 : @r1 = @r2 := eq_of_heq h2
    subst h3
    rfl
  · intro C F G η₁ η₂ h
    rcases η₁ with ⟨c1, n1⟩
    rcases η₂ with ⟨c2, n2⟩
    have h1 : c1 = c2 :=
      congrArg (fun e : OMA.S_mo_435600.PseudoNat (OMA.S_mo_435600.promote F)
        (OMA.S_mo_435600.promote G) => e.comp) h
    subst h1
    rfl
  · intro C P
    refine ⟨⟨⟨fun x => ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩,
      fun f => ⟨⟨fun _ => PUnit.unit, fun _ => rfl⟩, ⟨fun _ => PUnit.unit, fun _ => rfl⟩,
        fun _ => rfl, fun _ => rfl⟩⟩, trivial, ?_⟩, ?_⟩
    · intro θ _
      rcases θ with ⟨c2, n2⟩
      have hc : c2 = fun x => ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl,
          fun _ _ => rfl⟩ := funext fun x => hF _ (c2 x) _
      subst hc
      have hn : @n2 = fun {x y} f => ⟨⟨fun _ => PUnit.unit, fun _ => rfl⟩,
          ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩ := by
        funext x y f
        exact hNI _ _ _ _ _
      subst hn
      rfl
    · intro η θ
      refine ⟨⟨fun x => ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ _ => rfl⟩, trivial, ?_⟩
      intro m _
      rcases m with ⟨a1, c1⟩
      have e : a1 = fun x => ⟨fun _ => PUnit.unit, fun _ => rfl⟩ :=
        funext fun x => hNT _ _ _ _ _
      subst e
      rfl
  · let B : OMA.S_mo_435600.SmallCat :=
      { Obj := PUnit
        Hom := fun _ _ => Bool
        id := fun _ => false
        comp := fun f g => xor f g
        id_comp := fun f => by cases f <;> rfl
        comp_id := fun f => by cases f <;> rfl
        assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl }
    let F : OMA.S_mo_435600.StrictCatFunctor OMA.S_mo_435600.unitCat :=
      { fiber := fun _ => B
        reidx := fun _ => OMA.S_mo_435600.idFunctor B
        reidx_id := fun _ => rfl
        reidx_comp := fun _ _ => rfl }
    have hx : ∀ X c : Bool, xor X c = xor c X := Bool.xor_comm
    refine ⟨OMA.S_mo_435600.unitCat, F,
      ⟨fun x => ⟨fun _ => false, fun _ => Bool.xor_comm _ _⟩, fun f a =>
        hx (((OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F)).nat f).hom.app a) false⟩,
      ⟨fun x => ⟨fun _ => true, fun _ => Bool.xor_comm _ _⟩, fun f a =>
        hx (((OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F)).nat f).hom.app a) true⟩,
      ?_⟩
    intro h
    have h1 := congrArg (fun m : OMA.S_mo_435600.Modification
      (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F))
      (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F)) =>
        (m.app PUnit.unit).app PUnit.unit) h
    exact Bool.false_ne_true h1
