import OMAStatements.S_mo_506096
import Mathlib

/-!
Transport naturality to the distinguished point. In dimension two the identity
component identifies both maps by the whiskering laws. Boolean conjunction and
the two-element order give the obstructions. For mates, cancel the middle
unit and counit by the triangle identity.
-/

open OMA.S_mo_506096 in
theorem OMA.solution : type_of% @OMA.S_mo_506096.main := by
  have nat {D : SmallCat} {X Y Z : D.Obj} (p : X = Z) (q : Y = Z)
      (a : D.Hom X Y) (f : D.Hom X X) (g : D.Hom Y Y)
      (h : D.comp a f = D.comp g a) :
      D.comp (castHom p q a) (castHom p p f) =
        D.comp (castHom q q g) (castHom p q a) := by
    cases p
    cases q
    exact h
  let L : SmallCat := {
    Obj := Bool
    Hom := fun a b => PLift (a = true → b = true)
    id := fun _ => ⟨fun h => h⟩
    comp := fun g f => ⟨fun h => g.down (f.down h)⟩
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl }
  let I : CatFunctor L L := ⟨fun x => x, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  let B : CatFunctor L L := ⟨fun _ => false, fun _ => L.id false, fun _ => rfl,
    fun _ _ => rfl⟩
  let T : CatFunctor L L := ⟨fun _ => true, fun _ => L.id true, fun _ => rfl,
    fun _ _ => rfl⟩
  let t : NatTrans B I := ⟨fun _ => ⟨fun h => Bool.noConfusion h⟩,
    fun _ => Subsingleton.elim _ _⟩
  have extN {C D : SmallCat} {F G : CatFunctor C D} (a b : NatTrans F G)
      (h : ∀ X, a.app X = b.app X) : a = b := by
    cases a
    cases b
    congr
    exact funext h
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D F G α a b ha hab _
    have eq (f : C.cat.Hom C.pt C.pt) :
        endMap G f = D.cat.comp (D.cat.comp a (endMap F f)) b := by
      have e := nat F.map_pt G.map_pt _ _ _ (α.natural f)
      rw [ha] at e
      unfold endMap
      rw [e, D.cat.comp_assoc, hab, D.cat.comp_id]
    refine ⟨eq, ?_⟩
    intro hc f
    rw [eq, hc a, D.cat.comp_assoc, hab, D.cat.comp_id]
  · let A : SmallCat := {
      Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => true
      comp := fun g f => g && f
      id_comp := fun f => by cases f <;> rfl
      comp_id := fun f => by cases f <;> rfl
      comp_assoc := fun h g f => Bool.and_assoc h g f }
    let P : PointedCat := ⟨A, ()⟩
    let F : PointedFunctor P P := ⟨⟨fun x => x, fun f => f, fun _ => rfl,
      fun _ _ => rfl⟩, rfl⟩
    let G : PointedFunctor P P := ⟨⟨fun x => x, fun _ => true, fun _ => rfl,
      fun _ _ => rfl⟩, rfl⟩
    exact ⟨P, P, F, G, ⟨fun _ => false, fun _ => rfl⟩, Bool.and_comm, false,
      Bool.false_ne_true⟩
  · intro C D F G α f
    have e := nat F.map_unit G.map_unit _ _ _ (α.trans.natural f)
    rw [α.unit_coh, D.cat.id_comp, D.cat.comp_id] at e
    exact e
  · let M : StrictMonCat := {
      cat := L
      unit := false
      tensor := fun x y => x || y
      tensorHom := fun f g => ⟨fun h => by
        rw [Bool.or_eq_true] at h ⊢
        exact h.imp f.down g.down⟩
      tensorHom_id := fun _ _ => Subsingleton.elim _ _
      tensorHom_comp := fun _ _ _ _ => Subsingleton.elim _ _
      tensor_unit_left := fun x => by cases x <;> rfl
      tensor_unit_right := fun x => by cases x <;> rfl
      tensor_assoc := fun x y z => Bool.or_assoc x y z }
    let F : StrictMonFunctor M M := ⟨B, rfl, fun _ _ => rfl⟩
    let G : StrictMonFunctor M M := ⟨I, rfl, fun _ _ => rfl⟩
    exact ⟨M, M, F, G, ⟨t, Subsingleton.elim _ _⟩, true,
      fun ⟨i, _⟩ => Bool.noConfusion (i.down rfl)⟩
  · intro C D F G α ha
    let E := D.twoCat
    have tr {X Y : E.Obj} {u v u' v' : E.Hom1 X Y} (p : u = u') (q : v = v')
        (a : E.Hom2 u v) (b : E.Hom2 u' v') (h : (q ▸ (p ▸ a)) = b) :
        HEq a b := by
      cases p
      cases q
      exact heq_of_eq h
    have aux {X Y Z : E.Obj} (p : X = Z) (q : Y = Z) (a : E.Hom1 X Y)
        (e : castHom1 p q a = E.id1 Z)
        {u v : E.Hom1 X X} {w z : E.Hom1 Y Y} (s : E.Hom2 u v) (r : E.Hom2 w z)
        (h : HEq (E.hcomp2 (E.id2 a) s) (E.hcomp2 r (E.id2 a))) :
        HEq (castEndHom2 p s) (castEndHom2 q r) := by
      cases p
      subst Y
      change a = E.id1 X at e
      subst a
      exact (tr _ _ _ _ (E.hcomp2_id1_left s)).symm.trans
        (h.trans (tr _ _ _ _ (E.hcomp2_id1_right r)))
    have eq (x : (endCat C).Obj) : (endFunctor F).obj x = (endFunctor G).obj x := by
      have help {X Y Z : E.Obj} (p : X = Z) (q : Y = Z) (a : E.Hom1 X Y)
          (e : castHom1 p q a = E.id1 Z) (u : E.Hom1 X X) (w : E.Hom1 Y Y)
          (h : E.comp1 a u = E.comp1 w a) : castHom1 p p u = castHom1 q q w := by
        cases p
        subst Y
        change a = E.id1 X at e
        subst a
        rw [E.id1_comp1, E.comp1_id1] at h
        exact h
      exact help F.map_pt G.map_pt _ ha _ _ (α.nat1 x)
    have extF {A B : SmallCat} (U V : CatFunctor A B) (ho : ∀ x, U.obj x = V.obj x)
        (hm : ∀ {x y} (f : A.Hom x y), HEq (U.map f) (V.map f)) : U = V := by
      cases U with | mk u m _ _ =>
        cases V with | mk v n _ _ =>
          have huv : u = v := funext ho
          subst v
          have em : @m = @n := by
            funext x y f
            exact eq_of_heq (hm f)
          subst n
          rfl
    have ef : endFunctor F = endFunctor G := by
      apply extF _ _ eq
      intro x y f
      exact aux F.map_pt G.map_pt _ ha (F.map2 f) (G.map2 f)
        (tr (α.nat1 x) (α.nat1 y) _ _ (α.nat2 f))
    rw [ef]
    exact ⟨NatTrans.id _⟩
  · let A : StrictTwoCat := {
      Obj := Unit
      Hom1 := fun _ _ => Bool
      Hom2 := fun f g => PLift (f = true → g = true)
      id1 := fun _ => true
      comp1 := fun g f => g && f
      id1_comp1 := fun f => by cases f <;> rfl
      comp1_id1 := fun f => by cases f <;> rfl
      comp1_assoc := fun h g f => Bool.and_assoc h g f
      id2 := fun _ => ⟨fun h => h⟩
      vcomp2 := fun g f => ⟨fun h => g.down (f.down h)⟩
      id2_vcomp2 := fun _ => rfl
      vcomp2_id2 := fun _ => rfl
      vcomp2_assoc := fun _ _ _ => rfl
      hcomp2 := fun g f => ⟨fun h => by
        rw [Bool.and_eq_true] at h ⊢
        exact ⟨g.down h.1, f.down h.2⟩⟩
      hcomp2_id2 := fun _ _ => Subsingleton.elim _ _
      interchange := fun _ _ _ _ => Subsingleton.elim _ _
      hcomp2_id1_left := fun _ => Subsingleton.elim _ _
      hcomp2_id1_right := fun _ => Subsingleton.elim _ _ }
    let P : PointedTwoCat := ⟨A, ()⟩
    let F : PointedTwoFunctor P P := ⟨fun x => x, fun _ => true, fun _ => ⟨fun h => h⟩,
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
    let G : PointedTwoFunctor P P := ⟨fun x => x, fun f => f, fun a => a,
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
    refine ⟨P, P, F, G, ⟨fun _ => false, ?_, ?_⟩, ?_⟩
    · intro _ _ f
      cases f <;> rfl
    · intro _ _ _ _ _
      exact Subsingleton.elim _ _
    · intro s
      exact Bool.noConfusion ((s.app false).down rfl)
  · intro C D F R a
    apply extN
    intro Y
    dsimp only [mate, NatTrans.id]
    rw [D.comp_id, a.triangle_right]
  · intro C D F G H R S U a b c β α
    apply extN
    intro Y
    let m := (mate b c β).app Y
    have e : D.comp (b.counit Y) (G.map m) =
        D.comp (c.counit Y) (β.app (U.obj Y)) := by
      dsimp only [m, mate]
      rw [G.map_comp, ← D.comp_assoc, ← b.counit_nat, D.comp_assoc,
        b.triangle_left, D.comp_id]
    change C.comp (R.map (D.comp (c.counit Y) (D.comp (β.app _) (α.app _)))) _ =
      C.comp (C.comp (R.map (D.comp (b.counit Y) (α.app _))) (a.unit _)) m
    rw [C.comp_assoc, a.unit_nat, ← C.comp_assoc, ← R.map_comp,
      D.comp_assoc (b.counit Y), α.natural, ← D.comp_assoc (b.counit Y), e, D.comp_assoc]
  · let a : Adjunction B T := ⟨fun _ => ⟨fun _ => rfl⟩, fun _ => Subsingleton.elim _ _,
      fun _ => ⟨fun h => Bool.noConfusion h⟩, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    let b : Adjunction I I := ⟨L.id, fun _ => rfl, L.id, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
    exact ⟨L, L, B, I, T, I, a, b, t, fun s => Bool.noConfusion ((s.app false).down rfl)⟩
