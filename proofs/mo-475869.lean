import OMAStatements.S_mo_475869
import Mathlib

open OMA.S_mo_475869 in
theorem OMA.solution : type_of% @OMA.S_mo_475869.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E S t
    have flat_sharp : ∀ {X : S.Obj} {Y : E.Obj} (f : S.Hom X (t.dirImg.obj Y)),
        S.comp (t.adj.unit.app X)
          (t.dirImg.map (E.comp (t.invImg.map f) (t.adj.counit.app Y))) = f := by
      intro X Y f
      have s1 : t.dirImg.map (E.comp (t.invImg.map f) (t.adj.counit.app Y)) =
          S.comp (t.dirImg.map (t.invImg.map f)) (t.dirImg.map (t.adj.counit.app Y)) :=
        t.dirImg.map_comp (t.invImg.map f) (t.adj.counit.app Y)
      have s2 : S.comp (t.adj.unit.app X) (t.dirImg.map (t.invImg.map f)) =
          S.comp f (t.adj.unit.app (t.dirImg.obj Y)) := (t.adj.unit.naturality f).symm
      exact (congrArg (S.comp (t.adj.unit.app X)) s1).trans
        ((S.assoc (t.adj.unit.app X) (t.dirImg.map (t.invImg.map f))
            (t.dirImg.map (t.adj.counit.app Y))).symm.trans
          ((congrArg (fun k => S.comp k (t.dirImg.map (t.adj.counit.app Y))) s2).trans
            ((S.assoc f (t.adj.unit.app (t.dirImg.obj Y))
                (t.dirImg.map (t.adj.counit.app Y))).trans
              ((congrArg (S.comp f) (t.adj.right_triangle Y)).trans (S.comp_id f)))))
    have sharp_comp : ∀ {W : S.Obj} {X Y : E.Obj} (g : E.Hom (t.invImg.obj W) X)
        (k : E.Hom X Y),
        S.comp (t.adj.unit.app W) (t.dirImg.map (E.comp g k)) =
          S.comp (S.comp (t.adj.unit.app W) (t.dirImg.map g)) (t.dirImg.map k) := by
      intro W X Y g k
      exact (congrArg (S.comp (t.adj.unit.app W)) (t.dirImg.map_comp g k)).trans
        (S.assoc (t.adj.unit.app W) (t.dirImg.map g) (t.dirImg.map k)).symm
    have flat_comp : ∀ {X : S.Obj} {Y Z : E.Obj} (u : S.Hom X (t.dirImg.obj Y))
        (f : E.Hom Y Z),
        E.comp (E.comp (t.invImg.map u) (t.adj.counit.app Y)) f =
          E.comp (t.invImg.map (S.comp u (t.dirImg.map f))) (t.adj.counit.app Z) := by
      intro X Y Z u f
      exact (E.assoc (t.invImg.map u) (t.adj.counit.app Y) f).trans
        ((congrArg (E.comp (t.invImg.map u)) (t.adj.counit.naturality f).symm).trans
          ((E.assoc (t.invImg.map u) (t.invImg.map (t.dirImg.map f))
              (t.adj.counit.app Z)).symm.trans
            (congrArg (fun k => E.comp k (t.adj.counit.app Z))
              (t.invImg.map_comp u (t.dirImg.map f)).symm)))
    have hRterm : PreservesTerminal t.dirImg := by
      intro T hT X
      obtain ⟨⟨g⟩, _⟩ := hT (t.invImg.obj X)
      refine ⟨⟨S.comp (t.adj.unit.app X) (t.dirImg.map g)⟩, fun f1 f2 => ?_⟩
      have h := (hT (t.invImg.obj X)).2 (E.comp (t.invImg.map f1) (t.adj.counit.app T))
        (E.comp (t.invImg.map f2) (t.adj.counit.app T))
      exact (flat_sharp f1).symm.trans
        ((congrArg (fun k => S.comp (t.adj.unit.app X) (t.dirImg.map k)) h).trans
          (flat_sharp f2))
    have hRpb : PreservesPullbacks t.dirImg := by
      intro P X Y Z p1 p2 f g hpb
      obtain ⟨hc, hU⟩ := hpb
      refine ⟨(t.dirImg.map_comp p1 f).symm.trans
        ((congrArg t.dirImg.map hc).trans (t.dirImg.map_comp p2 g)), fun W u v huv => ?_⟩
      have e : E.comp (E.comp (t.invImg.map u) (t.adj.counit.app X)) f =
          E.comp (E.comp (t.invImg.map v) (t.adj.counit.app Y)) g :=
        (flat_comp u f).trans
          ((congrArg (fun k => E.comp (t.invImg.map k) (t.adj.counit.app Z)) huv).trans
            (flat_comp v g).symm)
      obtain ⟨⟨h, h1, h2⟩, huniq⟩ := hU _ _ _ e
      refine ⟨⟨S.comp (t.adj.unit.app W) (t.dirImg.map h), ?_, ?_⟩,
        fun k1 k2 hk1 hk2 hk1' hk2' => ?_⟩
      · exact (sharp_comp h p1).symm.trans
          ((congrArg (fun k => S.comp (t.adj.unit.app W) (t.dirImg.map k)) h1).trans
            (flat_sharp u))
      · exact (sharp_comp h p2).symm.trans
          ((congrArg (fun k => S.comp (t.adj.unit.app W) (t.dirImg.map k)) h2).trans
            (flat_sharp v))
      · have q : E.comp (t.invImg.map k1) (t.adj.counit.app P) =
            E.comp (t.invImg.map k2) (t.adj.counit.app P) :=
          huniq _ _
            ((flat_comp k1 p1).trans
              (congrArg (fun k => E.comp (t.invImg.map k) (t.adj.counit.app X)) hk1))
            ((flat_comp k1 p2).trans
              (congrArg (fun k => E.comp (t.invImg.map k) (t.adj.counit.app Y)) hk2))
            ((flat_comp k2 p1).trans
              (congrArg (fun k => E.comp (t.invImg.map k) (t.adj.counit.app X)) hk1'))
            ((flat_comp k2 p2).trans
              (congrArg (fun k => E.comp (t.invImg.map k) (t.adj.counit.app Y)) hk2'))
        exact (flat_sharp k1).symm.trans
          ((congrArg (fun k => S.comp (t.adj.unit.app W) (t.dirImg.map k)) q).trans
            (flat_sharp k2))
    refine ⟨?_, ?_⟩
    · intro T hT
      exact hRterm _ (t.invImg_preserves_terminal T hT)
    · intro P X Y Z p1 p2 f g hpb
      exact hRpb _ _ _ _ (t.invImg_preserves_pullbacks p1 p2 f g hpb)
  · intro S T
    have emext : ∀ {A B : EMObj T.monad} (f g : EMHom T.monad A B), f.hom = g.hom → f = g := by
      intro A B f g h
      cases f with
      | mk a ha =>
        cases g with
        | mk b hb =>
          have h' : a = b := h
          subst h'
          rfl
    have hFt : PreservesTerminal (emFree T.monad) := by
      intro T0 hT0 A
      have hT1 := T.preserves_terminal T0 hT0
      obtain ⟨⟨h⟩, _⟩ := hT1 (EMObj.carrier A)
      exact ⟨⟨⟨h, (hT1 _).2 _ _⟩⟩, fun f g => emext f g ((hT1 _).2 _ _)⟩
    have hFp : PreservesPullbacks (emFree T.monad) := by
      intro P X Y Z p1 p2 f g hpb
      obtain ⟨hc, hU⟩ := T.preserves_pullbacks p1 p2 f g hpb
      refine ⟨emext _ _ hc, fun W u v huv => ?_⟩
      have huv' : S.comp (EMHom.hom u) (T.monad.endofunctor.map f) =
          S.comp (EMHom.hom v) (T.monad.endofunctor.map g) := congrArg EMHom.hom huv
      obtain ⟨⟨h, h1, h2⟩, huniq⟩ := hU (EMObj.carrier W) (EMHom.hom u) (EMHom.hom v) huv'
      have nat1 : S.comp (T.monad.mult.app P) (T.monad.endofunctor.map p1) =
          S.comp (T.monad.endofunctor.map (T.monad.endofunctor.map p1)) (T.monad.mult.app X) :=
        (T.monad.mult.naturality p1).symm
      have nat2 : S.comp (T.monad.mult.app P) (T.monad.endofunctor.map p2) =
          S.comp (T.monad.endofunctor.map (T.monad.endofunctor.map p2)) (T.monad.mult.app Y) :=
        (T.monad.mult.naturality p2).symm
      have hab : S.comp (S.comp (EMObj.act W) (EMHom.hom u)) (T.monad.endofunctor.map f) =
          S.comp (S.comp (EMObj.act W) (EMHom.hom v)) (T.monad.endofunctor.map g) :=
        (S.assoc (EMObj.act W) (EMHom.hom u) (T.monad.endofunctor.map f)).trans
          ((congrArg (S.comp (EMObj.act W)) huv').trans
            (S.assoc (EMObj.act W) (EMHom.hom v) (T.monad.endofunctor.map g)).symm)
      have e1 : S.comp (S.comp (EMObj.act W) h) (T.monad.endofunctor.map p1) =
          S.comp (EMObj.act W) (EMHom.hom u) :=
        (S.assoc (EMObj.act W) h (T.monad.endofunctor.map p1)).trans
          (congrArg (S.comp (EMObj.act W)) h1)
      have e2 : S.comp (S.comp (EMObj.act W) h) (T.monad.endofunctor.map p2) =
          S.comp (EMObj.act W) (EMHom.hom v) :=
        (S.assoc (EMObj.act W) h (T.monad.endofunctor.map p2)).trans
          (congrArg (S.comp (EMObj.act W)) h2)
      have e3 : S.comp (S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P))
          (T.monad.endofunctor.map p1) = S.comp (EMObj.act W) (EMHom.hom u) :=
        (S.assoc (T.monad.endofunctor.map h) (T.monad.mult.app P)
            (T.monad.endofunctor.map p1)).trans
          ((congrArg (S.comp (T.monad.endofunctor.map h)) nat1).trans
            ((S.assoc (T.monad.endofunctor.map h)
                (T.monad.endofunctor.map (T.monad.endofunctor.map p1))
                (T.monad.mult.app X)).symm.trans
              ((congrArg (fun k => S.comp k (T.monad.mult.app X))
                  (T.monad.endofunctor.map_comp h (T.monad.endofunctor.map p1)).symm).trans
                ((congrArg (fun k => S.comp (T.monad.endofunctor.map k) (T.monad.mult.app X))
                    h1).trans (EMHom.comm u).symm))))
      have e4 : S.comp (S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P))
          (T.monad.endofunctor.map p2) = S.comp (EMObj.act W) (EMHom.hom v) :=
        (S.assoc (T.monad.endofunctor.map h) (T.monad.mult.app P)
            (T.monad.endofunctor.map p2)).trans
          ((congrArg (S.comp (T.monad.endofunctor.map h)) nat2).trans
            ((S.assoc (T.monad.endofunctor.map h)
                (T.monad.endofunctor.map (T.monad.endofunctor.map p2))
                (T.monad.mult.app Y)).symm.trans
              ((congrArg (fun k => S.comp k (T.monad.mult.app Y))
                  (T.monad.endofunctor.map_comp h (T.monad.endofunctor.map p2)).symm).trans
                ((congrArg (fun k => S.comp (T.monad.endofunctor.map k) (T.monad.mult.app Y))
                    h2).trans (EMHom.comm v).symm))))
      have hcomm : S.comp (EMObj.act W) h =
          S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P) :=
        (hU _ (S.comp (EMObj.act W) (EMHom.hom u)) (S.comp (EMObj.act W) (EMHom.hom v))
          hab).2 _ _ e1 e2 e3 e4
      exact ⟨⟨⟨h, hcomm⟩, emext _ _ h1, emext _ _ h2⟩, fun _ _ a1 a2 a3 a4 =>
        emext _ _ (huniq _ _ (congrArg EMHom.hom a1) (congrArg EMHom.hom a2)
          (congrArg EMHom.hom a3) (congrArg EMHom.hom a4))⟩
    let adj : CatAdjunction (emFree T.monad) (emForget T.monad) :=
      { unit := ⟨T.monad.unit.app, fun f => T.monad.unit.naturality f⟩
        counit := ⟨fun (A : EMObj T.monad) => ⟨A.act, A.act_mult.symm⟩,
          fun {A B} (f : EMHom T.monad A B) => emext _ _ f.comm.symm⟩
        left_triangle := fun X => emext _ _ (T.monad.right_unit X)
        right_triangle := fun (Y : EMObj T.monad) => Y.act_unit }
    refine ⟨{ invImg := emFree T.monad
              dirImg := emForget T.monad
              adj := adj
              invImg_preserves_terminal := hFt
              invImg_preserves_pullbacks := hFp }, rfl, rfl, rfl⟩
  · intro E S t
    have emext : ∀ {A B : EMObj (shapeCatMonad t)} (f g : EMHom (shapeCatMonad t) A B),
        f.hom = g.hom → f = g := by
      intro A B f g h
      cases f with
      | mk a ha =>
        cases g with
        | mk b hb =>
          have h' : a = b := h
          subst h'
          rfl
    let K : CatFunctor E (EMCat (shapeCatMonad t)) :=
      { obj := fun A =>
          { carrier := t.dirImg.obj A
            act := t.dirImg.map (t.adj.counit.app A)
            act_unit := t.adj.right_triangle A
            act_mult :=
              (t.dirImg.map_comp (t.invImg.map (t.dirImg.map (t.adj.counit.app A)))
                  (t.adj.counit.app A)).symm.trans
                ((congrArg t.dirImg.map (t.adj.counit.naturality (t.adj.counit.app A))).trans
                  (t.dirImg.map_comp (t.adj.counit.app (t.invImg.obj (t.dirImg.obj A)))
                    (t.adj.counit.app A))) }
        map := fun {A B} f =>
          { hom := t.dirImg.map f
            comm :=
              (t.dirImg.map_comp (t.adj.counit.app A) f).symm.trans
                ((congrArg t.dirImg.map (t.adj.counit.naturality f).symm).trans
                  (t.dirImg.map_comp (t.invImg.map (t.dirImg.map f)) (t.adj.counit.app B))) }
        map_id := fun A => emext _ _ (t.dirImg.map_id A)
        map_comp := fun f g => emext _ _ (t.dirImg.map_comp f g) }
    refine ⟨⟨K, rfl, rfl⟩, ?_⟩
    rintro ⟨c, hc1, hc2⟩
    have ka : ∀ A : EMObj (shapeCatMonad t),
        S.comp A.act (t.adj.unit.app A.carrier) =
          S.id ((shapeCatMonad t).endofunctor.obj A.carrier) := by
      intro A
      have e1 : A.act = c.app A.carrier :=
        (S.id_comp A.act).symm.trans
          ((congrArg (fun k => S.comp k A.act) (hc2 A.carrier).symm).trans
            ((S.assoc (c.app A.carrier) (t.adj.unit.app A.carrier) A.act).trans
              ((congrArg (S.comp (c.app A.carrier)) A.act_unit).trans
                (S.comp_id (c.app A.carrier)))))
      exact (congrArg (fun k => S.comp k (t.adj.unit.app A.carrier)) e1).trans (hc2 A.carrier)
    refine ⟨emFree (shapeCatMonad t),
      ⟨fun (A : EMObj (shapeCatMonad t)) => ⟨t.adj.unit.app A.carrier,
        (ka A).trans ((shapeCatMonad t).right_unit A.carrier).symm⟩,
        fun {A B} (f : EMHom (shapeCatMonad t) A B) =>
          emext _ _ (t.adj.unit.naturality f.hom)⟩,
      ⟨fun (A : EMObj (shapeCatMonad t)) => ⟨A.act, A.act_mult.symm⟩,
        fun {A B} (f : EMHom (shapeCatMonad t) A B) => emext _ _ f.comm.symm⟩,
      ⟨fun X => c.app X, fun f => c.naturality f⟩,
      ⟨fun X => t.adj.unit.app X, fun f => t.adj.unit.naturality f⟩,
      fun (A : EMObj (shapeCatMonad t)) => emext _ _ A.act_unit,
      fun (A : EMObj (shapeCatMonad t)) => emext _ _ (ka A),
      fun Y => hc2 Y, fun Y => hc1 Y⟩
  · let L : CatFunctor SetCat SetProdCat :=
      { obj := fun X => (X, X)
        map := fun f => (f, f)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let R : CatFunctor SetProdCat SetCat :=
      { obj := fun P => Prod.fst P × Prod.snd P
        map := fun f p => (Prod.fst f (Prod.fst p), Prod.snd f (Prod.snd p))
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let adj : CatAdjunction L R :=
      { unit := ⟨fun _ x => (x, x), fun _ => rfl⟩
        counit := ⟨fun _ => (Prod.fst, Prod.snd), fun _ => rfl⟩
        left_triangle := fun _ => rfl
        right_triangle := fun _ => rfl }
    have hLt : PreservesTerminal L := by
      intro T hT X
      obtain ⟨⟨f1⟩, u1⟩ := hT (Prod.fst X)
      obtain ⟨⟨f2⟩, u2⟩ := hT (Prod.snd X)
      exact ⟨⟨(f1, f2)⟩, fun _ _ => Prod.ext (u1 _ _) (u2 _ _)⟩
    have hLp : PreservesPullbacks L := by
      intro P X Y Z p1 p2 f g hpb
      obtain ⟨hc, hU⟩ := hpb
      refine ⟨Prod.ext hc hc, fun W u v huv => ?_⟩
      obtain ⟨⟨k1, hk1a, hk1b⟩, U1⟩ :=
        hU (Prod.fst W) (Prod.fst u) (Prod.fst v) (congrArg Prod.fst huv)
      obtain ⟨⟨k2, hk2a, hk2b⟩, U2⟩ :=
        hU (Prod.snd W) (Prod.snd u) (Prod.snd v) (congrArg Prod.snd huv)
      exact ⟨⟨(k1, k2), Prod.ext hk1a hk2a, Prod.ext hk1b hk2b⟩, fun _ _ ha1 ha2 hb1 hb2 =>
        Prod.ext (U1 _ _ (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)
            (congrArg Prod.fst hb1) (congrArg Prod.fst hb2))
          (U2 _ _ (congrArg Prod.snd ha1) (congrArg Prod.snd ha2)
            (congrArg Prod.snd hb1) (congrArg Prod.snd hb2))⟩
    refine ⟨{ invImg := L
              dirImg := R
              adj := adj
              invImg_preserves_terminal := hLt
              invImg_preserves_pullbacks := hLp }, ?_⟩
    rintro ⟨c, _, hc2⟩
    have h : (c.app Bool (true, false), c.app Bool (true, false)) =
        ((true, false) : Bool × Bool) := congrFun (hc2 Bool) (true, false)
    have h3 := congrArg Prod.fst h
    have h4 := congrArg Prod.snd h
    have h5 : true = false := h3.symm.trans h4
    cases h5
  · let OF : CatFunctor SetCat SetCat :=
      { obj := Option
        map := fun f => Option.map f
        map_id := fun _ => by
          funext o
          cases o <;> rfl
        map_comp := fun _ _ => by
          funext o
          cases o <;> rfl }
    let M : CatMonad SetCat :=
      { endofunctor := OF
        unit := ⟨fun _ x => some x, fun _ => rfl⟩
        mult := ⟨fun _ o => Option.bind o id, fun _ => by
          funext o
          cases o <;> rfl⟩
        assoc := fun _ => by
          funext o
          cases o <;> rfl
        left_unit := fun _ => rfl
        right_unit := fun _ => by
          funext o
          cases o <;> rfl }
    have hNT : ¬ PreservesTerminal M.endofunctor := by
      intro h
      have hU : IsTerminal SetCat Unit := fun _ => ⟨⟨fun _ => ()⟩, fun _ _ => funext fun _ => rfl⟩
      have h2 := (h Unit hU Unit).2 (fun _ => none) (fun _ => some ())
      have h3 : (none : Option Unit) = some () := congrFun h2 ()
      cases h3
    refine ⟨M, hNT, ?_⟩
    intro E t heq
    apply hNT
    rw [← heq]
    intro T hT X
    have hL := t.invImg_preserves_terminal T hT
    have fs : ∀ {X : SetCat.Obj} {Y : E.Obj} (f : SetCat.Hom X (t.dirImg.obj Y)),
        SetCat.comp (t.adj.unit.app X)
          (t.dirImg.map (E.comp (t.invImg.map f) (t.adj.counit.app Y))) = f := by
      intro X Y f
      have s1 : t.dirImg.map (E.comp (t.invImg.map f) (t.adj.counit.app Y)) =
          SetCat.comp (t.dirImg.map (t.invImg.map f)) (t.dirImg.map (t.adj.counit.app Y)) :=
        t.dirImg.map_comp (t.invImg.map f) (t.adj.counit.app Y)
      have s2 : SetCat.comp (t.adj.unit.app X) (t.dirImg.map (t.invImg.map f)) =
          SetCat.comp f (t.adj.unit.app (t.dirImg.obj Y)) := (t.adj.unit.naturality f).symm
      exact (congrArg (SetCat.comp (t.adj.unit.app X)) s1).trans
        ((SetCat.assoc (t.adj.unit.app X) (t.dirImg.map (t.invImg.map f))
            (t.dirImg.map (t.adj.counit.app Y))).symm.trans
          ((congrArg (fun k => SetCat.comp k (t.dirImg.map (t.adj.counit.app Y))) s2).trans
            ((SetCat.assoc f (t.adj.unit.app (t.dirImg.obj Y))
                (t.dirImg.map (t.adj.counit.app Y))).trans
              ((congrArg (SetCat.comp f) (t.adj.right_triangle Y)).trans
                (SetCat.comp_id f)))))
    obtain ⟨⟨g⟩, _⟩ := hL (t.invImg.obj X)
    refine ⟨⟨SetCat.comp (t.adj.unit.app X) (t.dirImg.map g)⟩, fun f1 f2 => ?_⟩
    have h := (hL (t.invImg.obj X)).2
      (E.comp (t.invImg.map f1) (t.adj.counit.app (t.invImg.obj T)))
      (E.comp (t.invImg.map f2) (t.adj.counit.app (t.invImg.obj T)))
    exact (fs (Y := t.invImg.obj T) f1).symm.trans
      ((congrArg (fun k => SetCat.comp (t.adj.unit.app X) (t.dirImg.map k)) h).trans
        (fs (Y := t.invImg.obj T) f2))
