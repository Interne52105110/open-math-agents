import OMAStatements.S_mo_373097
import Mathlib

/-!
Evaluate the structure maps degree by degree. Naturality and the unit laws
give the projections of the lax product. Conversely the projections detect
all coherence laws when the comparison is invertible. Compose lax structures
and transport multiplication by applying the same laws to the inner maps.
-/

open OMA.S_mo_373097 in
theorem OMA.solution : type_of% @OMA.S_mo_373097.main := by
  have extm {X Y : MarkedSSet} {f g : MarkedHom X Y}
      (h : ∀ n x, f.hom.app n x = g.hom.app n x) : f = g := by
    rcases f with ⟨⟨a, ha⟩, fa⟩
    rcases g with ⟨⟨b, hb⟩, fb⟩
    have e : a = b := funext fun n => funext (h n)
    subst b
    rfl
  have ev {X Y : MarkedSSet} {f g : MarkedHom X Y} (h : f = g) (n) (x) :
      f.hom.app n x = g.hom.app n x := congrArg (fun t => t.hom.app n x) h
  have mc (R : PointedEndofunctor) {X Y Z : MarkedSSet} (g : MarkedHom Y Z)
      (f : MarkedHom X Y) (n) (x) :
      (R.map g).hom.app n ((R.map f).hom.app n x) =
        (R.map (MarkedHom.comp g f)).hom.app n x := ev (R.map_comp g f).symm n x
  have nat {R : PointedEndofunctor} (L : LaxMonoidalStruct R)
      {X Y A B : MarkedSSet} (f : MarkedHom X A) (g : MarkedHom Y B) (n) (x) (y) :
      (L.mu A B).hom.app n ((R.map f).hom.app n x, (R.map g).hom.app n y) =
        (R.map (markedProdMap f g)).hom.app n ((L.mu X Y).hom.app n (x,y)) :=
    ev (L.mu_nat f g).symm n (x,y)
  have sectionMu {R : PointedEndofunctor} (L : LaxMonoidalStruct R)
      (ht : MarkedIso (markedTerm (R.obj markedUnit))) (X Y : MarkedSSet) :
      MarkedHom.comp (prodComparison R X Y) (L.mu X Y) =
        MarkedHom.id (markedProd (R.obj X) (R.obj Y)) := by
    obtain ⟨u, hu, _⟩ := ht
    have unique (n) (x y : (R.obj markedUnit).base.obj n) : x = y :=
      (ev hu n x).symm.trans (ev hu n y)
    apply extm
    rintro n ⟨x,y⟩
    apply Prod.ext
    · have h := congrArg ((R.map (markedRightUnitor X)).hom.app n)
        (nat L (MarkedHom.id X) (markedTerm Y) n x y)
      rw [R.map_id, unique n ((R.map (markedTerm Y)).hom.app n y)
        (L.eps.hom.app n PUnit.unit), mc] at h
      exact h.symm.trans (ev (L.right_unit X) n (x,PUnit.unit))
    · have h := congrArg ((R.map (markedLeftUnitor Y)).hom.app n)
        (nat L (markedTerm X) (MarkedHom.id Y) n x y)
      rw [R.map_id, unique n ((R.map (markedTerm X)).hom.app n x)
        (L.eps.hom.app n PUnit.unit), mc] at h
      exact h.symm.trans (ev (L.left_unit Y) n (PUnit.unit,y))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun _ L h => sectionMu L h, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X Y
    refine ⟨fun f => f.hom, fun g => ⟨g, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    rintro e ⟨x, rfl⟩
    rw [g.natural]
    exact Y.degen_marked _
  · intro X Y
    exact ⟨fun f => f.hom, fun g => ⟨g, fun _ _ => trivial⟩, fun _ => rfl, fun _ => rfl⟩
  · intro X Y
    refine ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, ?_⟩, rfl, rfl⟩
    rintro e ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x,y), Prod.ext hx hy⟩
  · intro X Y
    exact ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => trivial⟩, rfl, rfl⟩
  · intro R ht hp
    choose m hm using hp
    have splitm (X Y : MarkedSSet) (n) (x) (y) :
        (R.map (markedFst X Y)).hom.app n ((m X Y).hom.app n (x,y)) = x ∧
        (R.map (markedSnd X Y)).hom.app n ((m X Y).hom.app n (x,y)) = y := by
      have h := ev (hm X Y).2 n (x,y)
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have det (X Y : MarkedSSet) (n) (x y : (R.obj (markedProd X Y)).base.obj n)
        (a : (R.map (markedFst X Y)).hom.app n x = (R.map (markedFst X Y)).hom.app n y)
        (b : (R.map (markedSnd X Y)).hom.app n x = (R.map (markedSnd X Y)).hom.app n y) :
        x = y :=
      (ev (hm X Y).1 n x).symm.trans
        ((congrArg ((m X Y).hom.app n) (Prod.ext a b)).trans (ev (hm X Y).1 n y))
    have fst (X Y : MarkedSSet) (n) (x) (y) := (splitm X Y n x y).1
    have snd (X Y : MarkedSSet) (n) (x) (y) := (splitm X Y n x y).2
    have ln {X A Y B : MarkedSSet} (f : MarkedHom X A) (g : MarkedHom Y B) :
        MarkedHom.comp (R.map (markedProdMap f g)) (m X Y) =
        MarkedHom.comp (m A B) (markedProdMap (R.map f) (R.map g)) := by
      apply extm
      rintro n ⟨x,y⟩
      change (R.map (markedProdMap f g)).hom.app n ((m X Y).hom.app n (x,y)) =
        (m A B).hom.app n ((R.map f).hom.app n x, (R.map g).hom.app n y)
      apply det
      · rw [fst, mc]
        exact (ev (R.map_comp f (markedFst X Y)) n ((m X Y).hom.app n (x,y))).trans
          (congrArg ((R.map f).hom.app n) (fst X Y n x y))
      · rw [snd, mc]
        exact (ev (R.map_comp g (markedSnd X Y)) n ((m X Y).hom.app n (x,y))).trans
          (congrArg ((R.map g).hom.app n) (snd X Y n x y))
    have le (X Y : MarkedSSet) :
        MarkedHom.comp (m X Y) (markedProdMap (R.eta X) (R.eta Y)) =
        R.eta (markedProd X Y) := by
      apply extm
      rintro n ⟨x,y⟩
      change (m X Y).hom.app n ((R.eta X).hom.app n x, (R.eta Y).hom.app n y) = _
      apply det
      · rw [fst]
        exact ev (R.eta_nat (markedFst X Y)).symm n (x,y)
      · rw [snd]
        exact ev (R.eta_nat (markedSnd X Y)).symm n (x,y)
    refine ⟨⟨R.eta markedUnit, m, @ln, rfl, le, ?_, ?_, ?_⟩, ?_⟩
    · intro X Y Z
      apply extm
      rintro n ⟨⟨x,y⟩,z⟩
      change (R.map (markedAssoc X Y Z)).hom.app n
        ((m (markedProd X Y) Z).hom.app n ((m X Y).hom.app n (x,y), z)) =
        (m X (markedProd Y Z)).hom.app n (x, (m Y Z).hom.app n (y,z))
      apply det
      · rw [fst, mc]
        change (R.map (MarkedHom.comp (markedFst X Y) (markedFst (markedProd X Y) Z))).hom.app n _ = _
        rw [← mc, fst, fst]
      · rw [snd]
        apply det
        · rw [fst, mc, mc]
          change (R.map (MarkedHom.comp (markedSnd X Y) (markedFst (markedProd X Y) Z))).hom.app n _ = _
          rw [← mc, fst, snd]
        · rw [snd, mc, mc]
          exact snd _ _ _ _ _
    · intro X
      apply extm
      rintro n ⟨a,x⟩
      exact snd markedUnit X n ((R.eta markedUnit).hom.app n a) x
    · intro X
      apply extm
      rintro n ⟨x,a⟩
      exact fst X markedUnit n x ((R.eta markedUnit).hom.app n a)
    · intro L
      refine ⟨L.eps_eta, fun X Y => ?_⟩
      have h := congrArg (MarkedHom.comp (m X Y)) (sectionMu L ht X Y)
      change MarkedHom.comp (MarkedHom.comp (m X Y) (prodComparison R X Y)) (L.mu X Y) =
        m X Y at h
      rw [(hm X Y).1] at h
      exact h
  · intro R S L K
    let m (X Y : MarkedSSet) := MarkedHom.comp (R.map (K.mu X Y)) (L.mu (S.obj X) (S.obj Y))
    refine ⟨⟨(compPointed R S).eta markedUnit, m, ?_, rfl, ?_, ?_, ?_, ?_⟩⟩
    · intro X A Y B f g
      apply extm
      rintro n ⟨x,y⟩
      change (R.map (S.map (markedProdMap f g))).hom.app n
        ((R.map (K.mu X Y)).hom.app n ((L.mu _ _).hom.app n (x,y))) =
        (R.map (K.mu A B)).hom.app n ((L.mu _ _).hom.app n
          ((R.map (S.map f)).hom.app n x, (R.map (S.map g)).hom.app n y))
      change (R.obj (S.obj X)).base.obj n at x
      change (R.obj (S.obj Y)).base.obj n at y
      rw [nat L (S.map f) (S.map g) n x y, mc, mc, K.mu_nat]
    · intro X Y
      apply extm
      rintro n ⟨x,y⟩
      have h := ev (L.mu_eta (S.obj X) (S.obj Y)) n
        ((S.eta X).hom.app n x, (S.eta Y).hom.app n y)
      have k := ev (K.mu_eta X Y) n (x,y)
      exact (congrArg ((R.map (K.mu X Y)).hom.app n) h).trans
        ((ev (R.eta_nat (K.mu X Y)) n _).trans
          (congrArg ((R.eta _).hom.app n) k))
    · intro X Y Z
      apply extm
      rintro n ⟨⟨x,y⟩,z⟩
      let a := (L.mu (S.obj X) (S.obj Y)).hom.app n (x,y)
      let b := (L.mu (S.obj Y) (S.obj Z)).hom.app n (y,z)
      have e := nat L (K.mu X Y) (MarkedHom.id (S.obj Z)) n a z
      have d := nat L (MarkedHom.id (S.obj X)) (K.mu Y Z) n x b
      rw [R.map_id] at e d
      change (R.map (S.map (markedAssoc X Y Z))).hom.app n
        ((R.map (K.mu (markedProd X Y) Z)).hom.app n
          ((L.mu _ _).hom.app n ((R.map (K.mu X Y)).hom.app n a, (MarkedHom.id _).hom.app n z))) =
        (R.map (K.mu X (markedProd Y Z))).hom.app n
          ((L.mu _ _).hom.app n ((MarkedHom.id _).hom.app n x, (R.map (K.mu Y Z)).hom.app n b))
      rw [e, d, mc R (K.mu (markedProd X Y) Z), mc, mc, K.assoc]
      exact (mc R (MarkedHom.comp (K.mu X (markedProd Y Z))
          (markedProdMap (MarkedHom.id (S.obj X)) (K.mu Y Z)))
          (markedAssoc (S.obj X) (S.obj Y) (S.obj Z)) n
          ((L.mu (markedProd (S.obj X) (S.obj Y)) (S.obj Z)).hom.app n (a,z))).symm.trans
        (congrArg ((R.map (MarkedHom.comp (K.mu X (markedProd Y Z))
          (markedProdMap (MarkedHom.id (S.obj X)) (K.mu Y Z)))).hom.app n)
            (ev (L.assoc (S.obj X) (S.obj Y) (S.obj Z)) n ((x,y),z)))
    · intro X
      apply extm
      rintro n ⟨u,x⟩
      change (R.obj (S.obj X)).base.obj n at x
      have e := nat L K.eps (MarkedHom.id (S.obj X)) n (L.eps.hom.app n u) x
      rw [R.map_id] at e
      have k := R.eta_nat K.eps
      rw [← L.eps_eta] at k
      have t := congrArg ((R.map (S.map (markedLeftUnitor X))).hom.app n)
        (congrArg ((R.map (K.mu markedUnit X)).hom.app n) e)
      rw [mc R (K.mu markedUnit X),
        mc R (S.map (markedLeftUnitor X)) (MarkedHom.comp (K.mu markedUnit X)
          (markedProdMap K.eps (MarkedHom.id (S.obj X)))), K.left_unit] at t
      rw [show (R.map K.eps).hom.app n (L.eps.hom.app n u) =
          (R.eta (S.obj markedUnit)).hom.app n (K.eps.hom.app n u) from ev k n u, K.eps_eta] at t
      exact t.trans (ev (L.left_unit (S.obj X)) n (u,x))
    · intro X
      apply extm
      rintro n ⟨x,u⟩
      change (R.obj (S.obj X)).base.obj n at x
      have e := nat L (MarkedHom.id (S.obj X)) K.eps n x (L.eps.hom.app n u)
      rw [R.map_id] at e
      have k := R.eta_nat K.eps
      rw [← L.eps_eta] at k
      have t := congrArg ((R.map (S.map (markedRightUnitor X))).hom.app n)
        (congrArg ((R.map (K.mu X markedUnit)).hom.app n) e)
      rw [mc R (K.mu X markedUnit),
        mc R (S.map (markedRightUnitor X)) (MarkedHom.comp (K.mu X markedUnit)
          (markedProdMap (MarkedHom.id (S.obj X)) K.eps)), K.right_unit] at t
      rw [show (R.map K.eps).hom.app n (L.eps.hom.app n u) =
          (R.eta (S.obj markedUnit)).hom.app n (K.eps.hom.app n u) from ev k n u, K.eps_eta] at t
      exact t.trans (ev (L.right_unit (S.obj X)) n (x,u))
  · intro H R L hr
    have w (X Y : MarkedSSet) : H.W (L.mu X Y) := by
      apply H.w_two_of_three_left (H.w_prod (hr.2 X) (hr.2 Y))
      rw [L.mu_eta]
      exact hr.2 _
    refine ⟨w, fun ht X Y => ?_⟩
    apply H.w_two_of_three_left (w X Y)
    rw [sectionMu L ht]
    exact H.w_id _
  · intro R L M
    let X := M.carrier
    let m := MarkedHom.comp (R.map M.mul) (L.mu X X)
    let o := MarkedHom.comp (R.map M.one) L.eps
    have assoc : MarkedHom.comp m (markedProdMap m (MarkedHom.id (R.obj X))) =
        MarkedHom.comp m (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) m)
          (markedAssoc _ _ _)) := by
      apply extm
      rintro n ⟨⟨x,y⟩,z⟩
      let a := (L.mu X X).hom.app n (x,y)
      let b := (L.mu X X).hom.app n (y,z)
      have e := nat L M.mul (MarkedHom.id X) n a z
      have d := nat L (MarkedHom.id X) M.mul n x b
      rw [R.map_id] at e d
      have h := congrArg ((R.map M.mul).hom.app n) e
      have k := congrArg ((R.map M.mul).hom.app n) d
      rw [mc, M.mul_assoc] at h
      rw [mc] at k
      refine h.trans (Eq.trans ?_ k.symm)
      exact (mc R (MarkedHom.comp M.mul (markedProdMap (MarkedHom.id X) M.mul))
          (markedAssoc X X X) n ((L.mu (markedProd X X) X).hom.app n (a,z))).symm.trans
        (congrArg ((R.map (MarkedHom.comp M.mul
          (markedProdMap (MarkedHom.id X) M.mul))).hom.app n)
            (ev (L.assoc X X X) n ((x,y),z)))
    have left : MarkedHom.comp m (markedProdMap o (MarkedHom.id _)) = markedLeftUnitor _ := by
      apply extm
      rintro n ⟨u,x⟩
      have e := nat L M.one (MarkedHom.id X) n (L.eps.hom.app n u) x
      rw [R.map_id] at e
      have h := congrArg ((R.map M.mul).hom.app n) e
      rw [mc, M.one_mul] at h
      exact h.trans (ev (L.left_unit X) n (u,x))
    have right : MarkedHom.comp m (markedProdMap (MarkedHom.id _) o) = markedRightUnitor _ := by
      apply extm
      rintro n ⟨x,u⟩
      have e := nat L (MarkedHom.id X) M.one n x (L.eps.hom.app n u)
      rw [R.map_id] at e
      have h := congrArg ((R.map M.mul).hom.app n) e
      rw [mc, M.mul_one] at h
      exact h.trans (ev (L.right_unit X) n (x,u))
    refine ⟨⟨R.obj X, m, o, assoc, left, right⟩, rfl, rfl, ?_, ?_⟩
    · exact (R.eta_nat M.mul).symm.trans
        (congrArg (MarkedHom.comp (R.map M.mul)) (L.mu_eta X X).symm)
    · change MarkedHom.comp (R.eta X) M.one = MarkedHom.comp (R.map M.one) L.eps
      rw [L.eps_eta]
      exact (R.eta_nat M.one).symm
  · refine ⟨⟨sharpReplacement.eta markedUnit,
      fun X Y => ⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => trivial⟩,
      fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      ?_, fun _ _ => trivial, ?_⟩
    · intro X Y
      exact ⟨⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => ⟨trivial,trivial⟩⟩, rfl, rfl⟩
    · intro X
      exact ⟨⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => trivial⟩, rfl, rfl⟩
  · rintro ⟨g, _, h⟩
    have e := ev h 0 ((PUnit.unit, ULift.up true), (PUnit.unit, ULift.up false))
    have bad : true = false := (congrArg (fun p => p.1.2.down) e).symm.trans
      (congrArg (fun p => p.2.2.down) e)
    exact Bool.noConfusion bad
