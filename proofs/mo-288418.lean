import OMAStatements.S_mo_288418
import Mathlib

/-!
Standard adjunction yoga, done by hand for the home-made categories.
A cobordism-hypothesis equivalence `Hom(L Y, C) ≃ Map_G(Y, Hom(B, C))` gives a unit-counit
adjunction (unit = image of the identity, counit = preimage of the identity) and conversely
(`f ↦ R f ∘ η`, `g ↦ ε ∘ L g`); both round trips are the identity.  From an equivalence we get:
`L(G) ≅ B` (Yoneda at `g ↦ B.act g`), the fixed-point description of `Hom(L 1, C)`, preservation
of colimits (transpose cocones), and uniqueness of `L` (compare the two units).
With all tensors `Y ⊗_G B` the assignment `Y ↦ Y ⊗_G B` is a left adjoint (universal property).
For `Z/2` the identity functor is left adjoint to `Hom(B, -)`; `1` and `Z/2` are not isomorphic,
and the constant functor fails at the empty `G`-set.
-/

open OMA.S_mo_288418 in
theorem OMA.solution : type_of% @OMA.S_mo_288418.main := by
  have hext : ∀ {G : GroupData} {Y Z : GSet G} (f g : GSetHom Y Z),
      (∀ x, f.toFun x = g.toFun x) → f = g := by
    intro G Y Z f g h
    rcases f with ⟨f, _⟩
    rcases g with ⟨g, _⟩
    have e : f = g := funext h
    subst e
    rfl
  have hbij : ∀ {α β : Type} (b1 b2 : Bij α β), (∀ a, b1.toFun a = b2.toFun a) → b1 = b2 := by
    intro α β b1 b2 h
    have hi : ∀ b, b1.invFun b = b2.invFun b := fun b => by
      calc b1.invFun b = b2.invFun (b2.toFun (b1.invFun b)) := (b2.left_inv _).symm
        _ = b2.invFun (b1.toFun (b1.invFun b)) := by rw [h]
        _ = b2.invFun b := by rw [b1.right_inv]
    rcases b1 with ⟨f1, g1, _, _⟩
    rcases b2 with ⟨f2, g2, _, _⟩
    have e1 : f1 = f2 := funext h
    have e2 : g1 = g2 := funext hi
    subst e1 e2
    rfl
  have injE : ∀ {G : GroupData} {D : Cat.{1}} {B : RightGObj G D} {L : Functor (gSetCat G) D}
      (E : CobordismHomEquiv B L) {Y : GSet G} {C : D.Obj} (a b : D.Hom (L.obj Y) C),
      (E.equiv Y C).toFun a = (E.equiv Y C).toFun b → a = b := by
    intro G D B L E Y C a b h
    rw [← (E.equiv Y C).left_inv a, h, (E.equiv Y C).left_inv]
  have hRE : ∀ {G : GroupData} {D : Cat.{1}} {B : RightGObj G D} {L : Functor (gSetCat G) D}
      (E : CobordismHomEquiv B L) {Y : GSet G} {C : D.Obj} (f : D.Hom (L.obj Y) C),
      (E.equiv Y C).toFun f = (gSetCat G).comp ((cobordismRightFunctor B).map f)
        ((E.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))) := by
    intro G D B L E Y C f
    rw [← E.nat_right, D.comp_id]
  have hceq : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D) (L : Functor (gSetCat G) D)
      (E1 E2 : CobordismHomEquiv B L),
      (∀ Y C f, (E1.equiv Y C).toFun f = (E2.equiv Y C).toFun f) → E1 = E2 := by
    intro G D B L E1 E2 h
    rcases E1 with ⟨e1, _, _⟩
    rcases E2 with ⟨e2, _, _⟩
    have e : e1 = e2 := funext fun Y => funext fun C => hbij _ _ (h Y C)
    subst e
    rfl
  have hadj : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D) (L : Functor (gSetCat G) D)
      (A1 A2 : Adjunction L (cobordismRightFunctor B)),
      (∀ Y, A1.unit.app Y = A2.unit.app Y) → (∀ C, A1.counit.app C = A2.counit.app C) →
      A1 = A2 := by
    intro G D B L A1 A2 hu hc
    rcases A1 with ⟨⟨u1, _⟩, ⟨c1, _⟩, _, _⟩
    rcases A2 with ⟨⟨u2, _⟩, ⟨c2, _⟩, _, _⟩
    have e1 : u1 = u2 := funext hu
    have e2 : c1 = c2 := funext hc
    subst e1 e2
    rfl
  have adjToEq : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
      (L : Functor (gSetCat G) D) (A : Adjunction L (cobordismRightFunctor B)),
      ∃ E : CobordismHomEquiv B L,
        (∀ Y C f, (E.equiv Y C).toFun f =
          (gSetCat G).comp ((cobordismRightFunctor B).map f) (A.unit.app Y)) ∧
        (∀ Y C g, (E.equiv Y C).invFun g = D.comp (A.counit.app C) (L.map g)) := by
    intro G D B L A
    obtain ⟨η, hη⟩ : ∃ η : ∀ Y : GSet G, GSetHom Y ((cobordismRightFunctor B).obj (L.obj Y)),
        ∀ Y, A.unit.app Y = η Y := ⟨fun Y => A.unit.app Y, fun _ => rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : ∀ C : D.Obj, D.Hom (L.obj ((cobordismRightFunctor B).obj C)) C,
        ∀ C, A.counit.app C = ε C := ⟨fun C => A.counit.app C, fun _ => rfl⟩
    have nη : ∀ {X Y : GSet G} (f : GSetHom X Y),
        (gSetCat G).comp ((cobordismRightFunctor B).map (L.map f)) (η X) =
        (gSetCat G).comp (η Y) f := by
      intro X Y f
      rw [← hη, ← hη]
      exact A.unit.naturality f
    have nε : ∀ {C₁ C₂ : D.Obj} (v : D.Hom C₁ C₂),
        D.comp v (ε C₁) = D.comp (ε C₂) (L.map ((cobordismRightFunctor B).map v)) := by
      intro C₁ C₂ v
      rw [← hε, ← hε]
      exact A.counit.naturality v
    have ltri : ∀ X : GSet G, D.comp (ε (L.obj X)) (L.map (η X)) = D.id (L.obj X) := by
      intro X
      rw [← hε, ← hη]
      exact A.left_triangle X
    have rtri : ∀ Y : D.Obj, (gSetCat G).comp ((cobordismRightFunctor B).map (ε Y))
        (η ((cobordismRightFunctor B).obj Y)) = (gSetCat G).id ((cobordismRightFunctor B).obj Y) := by
      intro Y
      rw [← hε, ← hη]
      exact A.right_triangle Y
    refine ⟨{
      equiv := fun Y C => {
        toFun := fun f => (gSetCat G).comp ((cobordismRightFunctor B).map f) (η Y)
        invFun := fun g => D.comp (ε C) (L.map g)
        left_inv := fun f => ?_
        right_inv := fun g => ?_ }
      nat_left := fun {Y₁ Y₂} u C f => ?_
      nat_right := fun Y {C₁ C₂} v f => ?_ },
      fun Y _ f => (congrArg ((gSetCat G).comp ((cobordismRightFunctor B).map f)) (hη Y)).symm,
      fun _ C g => (congrArg (fun e => D.comp e (L.map g)) (hε C)).symm⟩
    · show D.comp (ε C) (L.map ((gSetCat G).comp ((cobordismRightFunctor B).map f) (η Y))) = f
      rw [L.map_comp, ← D.assoc, ← nε, D.assoc, ltri, D.comp_id]
    · show (gSetCat G).comp ((cobordismRightFunctor B).map (D.comp (ε C) (L.map g))) (η Y) = g
      rw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc, nη, ← (gSetCat G).assoc,
        rtri, (gSetCat G).id_comp]
    · show (gSetCat G).comp ((cobordismRightFunctor B).map (D.comp f (L.map u))) (η Y₁) =
        (gSetCat G).comp ((gSetCat G).comp ((cobordismRightFunctor B).map f) (η Y₂)) u
      rw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc, nη, ← (gSetCat G).assoc]
    · show (gSetCat G).comp ((cobordismRightFunctor B).map (D.comp v f)) (η Y) =
        (gSetCat G).comp ((cobordismRightFunctor B).map v)
          ((gSetCat G).comp ((cobordismRightFunctor B).map f) (η Y))
      rw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc]
  have eqToAdj : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
      (L : Functor (gSetCat G) D) (E : CobordismHomEquiv B L),
      ∃ A : Adjunction L (cobordismRightFunctor B),
        (∀ Y, A.unit.app Y = (E.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))) ∧
        (∀ C, A.counit.app C = (E.equiv ((cobordismRightFunctor B).obj C) C).invFun
          ((gSetCat G).id ((cobordismRightFunctor B).obj C))) := by
    intro G D B L E
    refine ⟨{
      unit := {
        app := fun Y => (E.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))
        naturality := fun {X Y} f => ?_ }
      counit := {
        app := fun C => (E.equiv ((cobordismRightFunctor B).obj C) C).invFun
          ((gSetCat G).id ((cobordismRightFunctor B).obj C))
        naturality := fun {C₁ C₂} v => ?_ }
      left_triangle := fun X => ?_
      right_triangle := fun Y => ?_ }, fun _ => rfl, fun _ => rfl⟩
    · show (gSetCat G).comp ((cobordismRightFunctor B).map (L.map f))
          ((E.equiv X (L.obj X)).toFun (D.id (L.obj X))) =
        (gSetCat G).comp ((E.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))) f
      rw [← hRE, ← E.nat_left, D.id_comp]
    · apply injE E
      show (E.equiv ((cobordismRightFunctor B).obj C₁) C₂).toFun (D.comp v
          ((E.equiv ((cobordismRightFunctor B).obj C₁) C₁).invFun
            ((gSetCat G).id ((cobordismRightFunctor B).obj C₁)))) =
        (E.equiv ((cobordismRightFunctor B).obj C₁) C₂).toFun (D.comp
          ((E.equiv ((cobordismRightFunctor B).obj C₂) C₂).invFun
            ((gSetCat G).id ((cobordismRightFunctor B).obj C₂)))
          (L.map ((cobordismRightFunctor B).map v)))
      rw [E.nat_right, E.nat_left, (E.equiv _ _).right_inv, (E.equiv _ _).right_inv,
        (gSetCat G).comp_id]
    · apply injE E
      show (E.equiv X (L.obj X)).toFun (D.comp
          ((E.equiv ((cobordismRightFunctor B).obj (L.obj X)) (L.obj X)).invFun
            ((gSetCat G).id ((cobordismRightFunctor B).obj (L.obj X))))
          (L.map ((E.equiv X (L.obj X)).toFun (D.id (L.obj X))))) =
        (E.equiv X (L.obj X)).toFun (D.id (L.obj X))
      rw [E.nat_left, (E.equiv _ _).right_inv, (gSetCat G).id_comp]
    · show (gSetCat G).comp ((cobordismRightFunctor B).map
          ((E.equiv ((cobordismRightFunctor B).obj Y) Y).invFun
            ((gSetCat G).id ((cobordismRightFunctor B).obj Y))))
          ((E.equiv ((cobordismRightFunctor B).obj Y)
            (L.obj ((cobordismRightFunctor B).obj Y))).toFun
            (D.id (L.obj ((cobordismRightFunctor B).obj Y)))) =
        (gSetCat G).id ((cobordismRightFunctor B).obj Y)
      rw [← hRE, (E.equiv _ _).right_inv]
  have pres : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
      (L : Functor (gSetCat G) D), CobordismHomEquiv B L → PreservesColimits L := by
    intro G D B L E J F c hc d
    obtain ⟨m', hm1, hm2⟩ := hc ⟨(cobordismRightFunctor B).obj d.pt,
      fun j => (E.equiv (F.obj j) d.pt).toFun (d.leg j), fun {j₁ j₂} u =>
        (E.nat_left (F.map u) d.pt (d.leg j₂)).symm.trans
          (congrArg (E.equiv (F.obj j₁) d.pt).toFun (d.comm u))⟩
    refine ⟨(E.equiv c.pt d.pt).invFun m', fun j => ?_, fun m2 hm2' => ?_⟩
    · exact injE E _ _ ((E.nat_left (c.leg j) d.pt ((E.equiv c.pt d.pt).invFun m')).trans
        ((congrArg (fun φ => (gSetCat G).comp φ (c.leg j))
          ((E.equiv c.pt d.pt).right_inv m')).trans (hm1 j)))
    · have h : (E.equiv c.pt d.pt).toFun m2 = m' := hm2 _ (fun j =>
        (E.nat_left (c.leg j) d.pt m2).symm.trans
          (congrArg (E.equiv (F.obj j) d.pt).toFun (hm2' j)))
      exact ((E.equiv c.pt d.pt).left_inv m2).symm.trans
        (congrArg (E.equiv c.pt d.pt).invFun h)
  have adjPres : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
      (L : Functor (gSetCat G) D), Adjunction L (cobordismRightFunctor B) →
      PreservesColimits L := by
    intro G D B L A
    obtain ⟨E, _⟩ := adjToEq G D B L A
    exact pres G D B L E
  have natiso : ∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
      (L₁ L₂ : Functor (gSetCat G) D), CobordismHomEquiv B L₁ → CobordismHomEquiv B L₂ →
      Nonempty (NatIso L₁ L₂) := by
    intro G D B L₁ L₂ E1 E2
    have nat1 : ∀ {X Y : GSet G} (f : GSetHom X Y),
        (gSetCat G).comp ((cobordismRightFunctor B).map (L₁.map f))
          ((E1.equiv X (L₁.obj X)).toFun (D.id (L₁.obj X))) =
        (gSetCat G).comp ((E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))) f := by
      intro X Y f
      rw [← hRE, ← E1.nat_left, D.id_comp]
    have nat2 : ∀ {X Y : GSet G} (f : GSetHom X Y),
        (gSetCat G).comp ((cobordismRightFunctor B).map (L₂.map f))
          ((E2.equiv X (L₂.obj X)).toFun (D.id (L₂.obj X))) =
        (gSetCat G).comp ((E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))) f := by
      intro X Y f
      rw [← hRE, ← E2.nat_left, D.id_comp]
    refine ⟨{
      hom := {
        app := fun Y => (E1.equiv Y (L₂.obj Y)).invFun
          ((E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y)))
        naturality := fun {X Y} f => ?_ }
      inv := {
        app := fun Y => (E2.equiv Y (L₁.obj Y)).invFun
          ((E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y)))
        naturality := fun {X Y} f => ?_ }
      left_inv := fun Y => ?_
      right_inv := fun Y => ?_ }⟩
    · apply injE E1
      show (E1.equiv X (L₂.obj Y)).toFun (D.comp (L₂.map f) ((E1.equiv X (L₂.obj X)).invFun
          ((E2.equiv X (L₂.obj X)).toFun (D.id (L₂.obj X))))) =
        (E1.equiv X (L₂.obj Y)).toFun (D.comp ((E1.equiv Y (L₂.obj Y)).invFun
          ((E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y)))) (L₁.map f))
      rw [E1.nat_right, E1.nat_left, (E1.equiv _ _).right_inv, (E1.equiv _ _).right_inv]
      exact nat2 f
    · apply injE E2
      show (E2.equiv X (L₁.obj Y)).toFun (D.comp (L₁.map f) ((E2.equiv X (L₁.obj X)).invFun
          ((E1.equiv X (L₁.obj X)).toFun (D.id (L₁.obj X))))) =
        (E2.equiv X (L₁.obj Y)).toFun (D.comp ((E2.equiv Y (L₁.obj Y)).invFun
          ((E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y)))) (L₂.map f))
      rw [E2.nat_right, E2.nat_left, (E2.equiv _ _).right_inv, (E2.equiv _ _).right_inv]
      exact nat1 f
    · apply injE E1
      show (E1.equiv Y (L₁.obj Y)).toFun (D.comp ((E2.equiv Y (L₁.obj Y)).invFun
          ((E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))))
          ((E1.equiv Y (L₂.obj Y)).invFun ((E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))))) =
        (E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))
      rw [E1.nat_right, (E1.equiv _ _).right_inv, ← hRE, (E2.equiv _ _).right_inv]
    · apply injE E2
      show (E2.equiv Y (L₂.obj Y)).toFun (D.comp ((E1.equiv Y (L₂.obj Y)).invFun
          ((E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))))
          ((E2.equiv Y (L₁.obj Y)).invFun ((E1.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))))) =
        (E2.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))
      rw [E2.nat_right, (E2.equiv _ _).right_inv, ← hRE, (E1.equiv _ _).right_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G D B L
    choose toA htoA using eqToAdj G D B L
    choose toE htoE using adjToEq G D B L
    refine ⟨⟨⟨toA, toE, fun E => ?_, fun A => ?_⟩⟩, ?_⟩
    · apply hceq
      intro Y C f
      exact ((htoE (toA E)).1 Y C f).trans ((congrArg
        ((gSetCat G).comp ((cobordismRightFunctor B).map f)) ((htoA E).1 Y)).trans (hRE E f).symm)
    · apply hadj
      · intro Y
        exact ((htoA (toE A)).1 Y).trans (((htoE A).1 Y _ _).trans (by
          rw [(cobordismRightFunctor B).map_id]
          exact (gSetCat G).id_comp _))
      · intro C
        exact ((htoA (toE A)).2 C).trans (((htoE A).2 _ _ _).trans (by
          rw [L.map_id]
          exact D.comp_id _))
    · rintro ⟨E⟩
      refine ⟨⟨{
        hom := (E.equiv (freeGSet G) B.obj).invFun ⟨fun g => B.act g, fun h g => B.act_mul h g⟩
        inv := ((E.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
          (D.id (L.obj (freeGSet G)))).toFun G.one
        left_inv := ?_
        right_inv := ?_ }⟩, fun C => ⟨{
        toFun := fun φ => ⟨((E.equiv (trivialGSet G) C).toFun φ).toFun (),
          fun g => (((E.equiv (trivialGSet G) C).toFun φ).equivariant g ()).symm⟩
        invFun := fun f => (E.equiv (trivialGSet G) C).invFun
          ⟨fun _ => f.1, fun g _ => (f.2 g).symm⟩
        left_inv := fun φ => ?_
        right_inv := fun f => Subtype.ext (congrArg (fun ψ => GSetHom.toFun ψ ())
          ((E.equiv (trivialGSet G) C).right_inv _)) }⟩⟩
      · refine injE E _ _ ((E.nat_right (freeGSet G)
          (((E.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
            (D.id (L.obj (freeGSet G)))).toFun G.one)
          ((E.equiv (freeGSet G) B.obj).invFun ⟨fun g => B.act g, fun h g => B.act_mul h g⟩)).trans
          ((congrArg ((gSetCat G).comp ((cobordismRightFunctor B).map
            (((E.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
              (D.id (L.obj (freeGSet G)))).toFun G.one)))
            ((E.equiv (freeGSet G) B.obj).right_inv _)).trans ?_))
        exact hext _ _ (fun x => (((E.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
          (D.id (L.obj (freeGSet G)))).equivariant x G.one).symm.trans
          (congrArg ((E.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
            (D.id (L.obj (freeGSet G)))).toFun (G.mul_one x)))
      · have h2 := hRE E ((E.equiv (freeGSet G) B.obj).invFun
          ⟨fun g => B.act g, fun h g => B.act_mul h g⟩)
        rw [(E.equiv _ _).right_inv] at h2
        exact (congrArg (fun φ => GSetHom.toFun φ G.one) h2).symm.trans B.act_one
      · apply injE E
        exact ((E.equiv _ _).right_inv _).trans (hext _ _ (fun x => by cases x; rfl))
  · intro G D B L₁ L₂
    exact ⟨fun ⟨E⟩ => pres G D B L₁ E, fun ⟨E1⟩ ⟨E2⟩ => natiso G D B L₁ L₂ E1 E2⟩
  · intro G D B T
    obtain ⟨mp, hmp1, hmp2⟩ : ∃ mp : (∀ {Y₁ Y₂ : GSet G}, GSetHom Y₁ Y₂ →
          D.Hom (T Y₁).obj (T Y₂).obj),
        (∀ {Y₁ Y₂ : GSet G} (u : GSetHom Y₁ Y₂) (y : Y₁.Carrier),
          D.comp (mp u) ((T Y₁).incl y) = (T Y₂).incl (u.toFun y)) ∧
        (∀ {Y₁ Y₂ : GSet G} (u : GSetHom Y₁ Y₂) (m : D.Hom (T Y₁).obj (T Y₂).obj),
          (∀ y, D.comp m ((T Y₁).incl y) = (T Y₂).incl (u.toFun y)) → m = mp u) :=
      ⟨fun {Y₁ Y₂} u => (T Y₁).desc (C := (T Y₂).obj) ⟨fun y => (T Y₂).incl (u.toFun y),
          fun g y => by
            show (T Y₂).incl (u.toFun (Y₁.act g y)) = D.comp ((T Y₂).incl (u.toFun y)) (B.act g)
            rw [u.equivariant, (T Y₂).equivariant]⟩,
        fun {Y₁ _} _ y => (T Y₁).desc_comp _ y, fun {Y₁ _} _ m h => (T Y₁).desc_uniq _ m h⟩
    have key : ∀ L : Functor (gSetCat G) D, Adjunction L (cobordismRightFunctor B) →
        ∃ L : Functor (gSetCat G) D,
          Nonempty (Adjunction L (cobordismRightFunctor B)) ∧ PreservesColimits L :=
      fun L A => ⟨L, ⟨A⟩, adjPres G D B L A⟩
    apply key {
      obj := fun Y => (T Y).obj
      map := fun u => mp u
      map_id := fun Y => (hmp2 ((gSetCat G).id Y) (D.id _) (fun _ => D.id_comp _)).symm
      map_comp := fun g f => (hmp2 ((gSetCat G).comp g f) (D.comp (mp g) (mp f))
        (fun y => (D.assoc _ _ _).trans ((congrArg (D.comp (mp g)) (hmp1 f y)).trans
          (hmp1 g (f.toFun y))))).symm }
    exact {
      unit := {
        app := fun Y => ⟨fun y => (T Y).incl y, fun g y => ((T Y).equivariant g y).symm⟩
        naturality := fun {_ _} f => hext _ _ (fun x => hmp1 f x) }
      counit := {
        app := fun C => (T ((cobordismRightFunctor B).obj C)).desc
          ((gSetCat G).id ((cobordismRightFunctor B).obj C))
        naturality := fun {C₁ C₂} v => by
          have e1 := (T ((cobordismRightFunctor B).obj C₁)).desc_uniq
            ((cobordismRightFunctor B).map v)
            (D.comp v ((T ((cobordismRightFunctor B).obj C₁)).desc
              ((gSetCat G).id ((cobordismRightFunctor B).obj C₁))))
            (fun f => (D.assoc _ _ _).trans (congrArg (D.comp v)
              ((T ((cobordismRightFunctor B).obj C₁)).desc_comp
                ((gSetCat G).id ((cobordismRightFunctor B).obj C₁)) f)))
          have e2 := (T ((cobordismRightFunctor B).obj C₁)).desc_uniq
            ((cobordismRightFunctor B).map v)
            (D.comp ((T ((cobordismRightFunctor B).obj C₂)).desc
              ((gSetCat G).id ((cobordismRightFunctor B).obj C₂)))
              (mp ((cobordismRightFunctor B).map v)))
            (fun f => (D.assoc _ _ _).trans ((congrArg (D.comp
              ((T ((cobordismRightFunctor B).obj C₂)).desc
                ((gSetCat G).id ((cobordismRightFunctor B).obj C₂))))
              (hmp1 ((cobordismRightFunctor B).map v) f)).trans
              ((T ((cobordismRightFunctor B).obj C₂)).desc_comp
                ((gSetCat G).id ((cobordismRightFunctor B).obj C₂)) _)))
          exact e1.trans e2.symm }
      left_triangle := fun X => by
        have e1 := (T X).desc_uniq
          (⟨fun y => (T X).incl y, fun g y => ((T X).equivariant g y).symm⟩ :
            GSetHom X ((cobordismRightFunctor B).obj (T X).obj))
          (D.comp ((T ((cobordismRightFunctor B).obj (T X).obj)).desc
            ((gSetCat G).id ((cobordismRightFunctor B).obj (T X).obj)))
            (mp (⟨fun y => (T X).incl y, fun g y => ((T X).equivariant g y).symm⟩ :
              GSetHom X ((cobordismRightFunctor B).obj (T X).obj))))
          (fun x => (D.assoc _ _ _).trans ((congrArg (D.comp
            ((T ((cobordismRightFunctor B).obj (T X).obj)).desc
              ((gSetCat G).id ((cobordismRightFunctor B).obj (T X).obj))))
            (hmp1 (⟨fun y => (T X).incl y, fun g y => ((T X).equivariant g y).symm⟩ :
              GSetHom X ((cobordismRightFunctor B).obj (T X).obj)) x)).trans
            ((T ((cobordismRightFunctor B).obj (T X).obj)).desc_comp
              ((gSetCat G).id ((cobordismRightFunctor B).obj (T X).obj)) _)))
        have e2 := (T X).desc_uniq
          (⟨fun y => (T X).incl y, fun g y => ((T X).equivariant g y).symm⟩ :
            GSetHom X ((cobordismRightFunctor B).obj (T X).obj))
          (D.id _) (fun _ => D.id_comp _)
        exact e1.trans e2.symm
      right_triangle := fun Y => hext _ _ (fun x =>
        (T ((cobordismRightFunctor B).obj Y)).desc_comp
          ((gSetCat G).id ((cobordismRightFunctor B).obj Y)) x) }
  · obtain ⟨A⟩ : Nonempty (Adjunction (Functor.id (gSetCat z2Group))
        (cobordismRightFunctor z2FramedObj)) := ⟨{
      unit := {
        app := fun Y => ⟨fun y => ⟨fun x => Y.act x y, fun h x => Y.act_mul h x y⟩,
          fun g y => hext _ _ (fun x => (Y.act_mul x g y).symm)⟩
        naturality := fun {_ _} f => hext _ _ (fun x => hext _ _ (fun z => f.equivariant z x)) }
      counit := {
        app := fun C => ⟨fun φ => φ.toFun false, fun g φ => by
          cases g
          · exact φ.equivariant false false
          · exact φ.equivariant true false⟩
        naturality := fun {_ _} _ => hext _ _ (fun _ => rfl) }
      left_triangle := fun X => hext _ _ (fun y => X.act_one y)
      right_triangle := fun _ => hext _ _ (fun φ => hext _ _ (fun x => by cases x <;> rfl)) }⟩
    refine ⟨⟨Functor.id (gSetCat z2Group), ⟨A⟩, adjPres _ _ _ _ A, ?_⟩, ?_⟩
    · rintro ⟨I⟩
      have h1 : I.hom.toFun (I.inv.toFun true) = true :=
        congrArg (fun φ => GSetHom.toFun φ true) I.right_inv
      have h2 : I.hom.toFun (I.inv.toFun false) = false :=
        congrArg (fun φ => GSetHom.toFun φ false) I.right_inv
      have h3 : I.hom.toFun (I.inv.toFun true) = I.hom.toFun (I.inv.toFun false) := rfl
      exact Bool.noConfusion (h1.symm.trans (h3.trans h2))
    · rintro ⟨E⟩
      have h := injE E (Y := ⟨Empty, fun _ e => e, fun _ => rfl, fun _ _ _ => rfl⟩)
        (C := freeGSet z2Group) ((gSetCat z2Group).id (freeGSet z2Group))
        ⟨fun x => !x, fun g x => by cases g <;> cases x <;> rfl⟩
        (hext _ _ (fun x => Empty.elim x))
      exact Bool.noConfusion (congrArg (fun φ => GSetHom.toFun φ false) h)
