import OMAStatements.S_mo_207758
import Mathlib

/-!
A nerve map is determined by its edge map. The triangle conditions
encode conjugacy, so inverse constructions descend to the quotients.
Use the dihedral group of order six and a Boolean cocycle for the examples.
-/

open OMA.S_mo_207758 in
theorem OMA.solution : type_of% @OMA.S_mo_207758.main := by
  have bij {X Y : Type} (f : X → Y) (g : Y → X)
      (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y) : IsBijective f :=
    ⟨fun x y h => (l x).symm.trans ((congrArg g h).trans (l y)), fun y => ⟨g y, r y⟩⟩
  let lift {H G : Grp} (f : GrpHom H G) : NerveMap H G :=
    ⟨f.toFun, fun p => (f.toFun p.1, f.toFun p.2), f.map_one,
      fun _ _ => rfl, fun x y => (f.map_mul x y).symm, fun _ _ => rfl,
      fun _ => Prod.ext f.map_one rfl, fun _ => Prod.ext rfl f.map_one⟩
  have based {H G : Grp} (f g : NerveMap H G) (h : ∀ x, f.f1 x = g.f1 x) :
      NerveBasedHtpy f g :=
    ⟨⟨G.one, f.f1, fun _ => G.mul_one _,  fun x => (G.one_mul _).trans (h x).symm⟩, rfl⟩
  have conj {H G : Grp} (f g : NerveMap H G) :
      NerveFreeHtpy f g ↔ HomConj (nervePi1 f) (nervePi1 g) := by
    constructor
    · rintro ⟨t⟩
      exact ⟨t.h0, fun x => (t.lower_tri x).trans (t.upper_tri x).symm⟩
    · rintro ⟨a,h⟩
      exact ⟨⟨a, fun x => G.mul a (g.f1 x), h, fun _ => rfl⟩⟩
  have center (G : Grp) (t : NerveHtpy (nerveId G) (nerveId G)) :
      ∀ x, G.mul x t.h0 = G.mul t.h0 x :=
    fun x => (t.lower_tri x).trans (t.upper_tri x).symm
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro H G
    constructor
    · let f : BasedHtpyClass H G → GrpHom H G := Quot.lift nervePi1 (by
        rintro a b ⟨t,ht⟩
        have h : a.f1 = b.f1 := by
          funext x
          have e := (t.lower_tri x).trans (t.upper_tri x).symm
          rwa [ht, G.mul_one, G.one_mul] at e
        change nervePi1 a = nervePi1 b
        have extH (u v : GrpHom H G) (he : u.toFun = v.toFun) : u = v := by
          cases u
          cases v
          congr
        exact extH _ _ h)
      refine ⟨f, fun _ => rfl, bij f (fun a => Quot.mk _ (lift a)) ?_ (fun _ => rfl)⟩
      intro x
      induction x using Quot.inductionOn with
      | h a => exact Quot.sound (based (lift (nervePi1 a)) a (fun _ => rfl))
    · let f : FreeHtpyClass H G → ConjClass H G :=
        Quot.lift (fun a => Quot.mk _ (nervePi1 a)) (fun a b h => Quot.sound ((conj a b).mp h))
      let g : ConjClass H G → FreeHtpyClass H G :=
        Quot.lift (fun a => Quot.mk _ (lift a))
          (fun a b h => Quot.sound ((conj (lift a) (lift b)).mpr h))
      refine ⟨f, fun _ => rfl, bij f g ?_ ?_⟩
      · intro x
        induction x using Quot.inductionOn with
        | h a => exact Quot.sound ((conj (lift (nervePi1 a)) a).mpr
            ⟨G.one, fun x => (G.mul_one (a.f1 x)).trans (G.one_mul _).symm⟩)
      · intro y
        induction y using Quot.inductionOn with
        | h a => rfl
  · intro G
    have compBij (f g : NerveMap G G) (t : NerveHtpy (nerveComp g f) (nerveId G)) :
        Function.Bijective (fun x => g.f1 (f.f1 x)) := by
      have e (x) : g.f1 (f.f1 x) = G.mul (G.mul t.h0 x) (G.inv t.h0) := by
        have h : G.mul (g.f1 (f.f1 x)) t.h0 = G.mul t.h0 x :=
          (t.lower_tri x).trans (t.upper_tri x).symm
        rw [← h, G.mul_assoc, G.mul_right_inv, G.mul_one]
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun y => G.mul (G.inv t.h0) (G.mul y t.h0), ?_, ?_⟩
      · intro x
        dsimp only
        rw [e, G.mul_assoc (G.mul _ _), G.mul_left_inv, G.mul_one,
          ← G.mul_assoc, G.mul_left_inv, G.one_mul]
      · intro x
        dsimp only
        rw [e, ← G.mul_assoc t.h0, G.mul_right_inv, G.one_mul,
          G.mul_assoc, G.mul_right_inv, G.mul_one]
    have fb (a : NerveSelfEquiv G) : Function.Bijective a.toMap.f1 := by
      refine ⟨fun x y h => (compBij _ _ a.left_htpy).1 (congrArg a.invMap.f1 h), ?_⟩
      intro y
      obtain ⟨x,h⟩ := (compBij _ _ a.right_htpy).2 y
      exact ⟨a.invMap.f1 x,h⟩
    let aut (a : NerveSelfEquiv G) : GrpAut G :=
      let e := Equiv.ofBijective _ (fb a)
      ⟨nervePi1 a.toMap, ⟨e.symm, e.injective (by
        rw [Equiv.apply_symm_apply]; exact a.toMap.s0_comm.symm),
        fun x y => e.injective (by
          have m : ∀ u v, e (G.mul u v) = G.mul (e u) (e v) := (nervePi1 a.toMap).map_mul
          rw [Equiv.apply_symm_apply, m, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩,
        e.symm_apply_apply, e.apply_symm_apply⟩
    let back (a : GrpAut G) : NerveSelfEquiv G :=
      ⟨lift a.toHom, lift a.invHom, (based (nerveComp (lift a.invHom) (lift a.toHom)) (nerveId G) a.left_inv).choose,
        (based (nerveComp (lift a.toHom) (lift a.invHom)) (nerveId G) a.right_inv).choose⟩
    let f : HomotopyAut G → OutGrp G :=
      Quot.lift (fun a => Quot.mk _ (aut a)) (fun a b h => Quot.sound ((conj a.toMap b.toMap).mp h))
    let g : OutGrp G → HomotopyAut G :=
      Quot.lift (fun a => Quot.mk _ (back a))
        (fun a b h => Quot.sound ((conj (back a).toMap (back b).toMap).mpr h))
    have hf : IsBijective f := by
      refine bij f g ?_ ?_
      · intro x
        induction x using Quot.inductionOn with
        | h a => exact Quot.sound ((conj (back (aut a)).toMap a.toMap).mpr
            ⟨G.one, fun x => (G.mul_one (a.toMap.f1 x)).trans (G.one_mul _).symm⟩)
      · intro y
        induction y using Quot.inductionOn with
        | h a => exact Quot.sound (show AutInnerEquiv (aut (back a)) a from
            ⟨G.one, fun x => (G.mul_one (a.toHom.toFun x)).trans (G.one_mul _).symm⟩)
    refine ⟨f,hf,?_,fun _ _ h _ _ e => h _ _ (hf.1 _ _ e)⟩
    intro a b
    refine ⟨aut a,aut b,rfl,rfl,?_⟩
    intro c h
    apply Quot.sound
    change HomConj (nervePi1 c.toMap) (grpAutComp (aut b) (aut a)).toHom
    rw [h]
    exact ⟨G.one, fun x => (G.mul_one (b.toMap.f1 (a.toMap.f1 x))).trans (G.one_mul _).symm⟩
  · intro G
    let f := fun t => (⟨_,center G t⟩ : Center G)
    let g := fun z : Center G =>
      (⟨z.val, fun x => G.mul z.val x, z.property, fun _ => rfl⟩ :
        NerveHtpy (nerveId G) (nerveId G))
    refine ⟨f,fun _ => rfl,bij f g ?_ (fun _ => rfl)⟩
    rintro ⟨a,d,l,u⟩
    have h : (fun x => G.mul a x) = d := funext u
    subst d
    rfl
  · let m : Bool × Fin 3 → Bool × Fin 3 → Bool × Fin 3 :=
      fun x y => (xor x.1 y.1, x.2 + if x.1 then -y.2 else y.2)
    let G : Grp := ⟨Bool × Fin 3,(false,0),m,fun x => (x.1, if x.1 then x.2 else -x.2),
      by unfold m; decide, by unfold m; decide, by unfold m; decide,
      by unfold m; decide, by unfold m; decide⟩
    have h : ∀ z : Bool × Fin 3, (∀ x, m x z = m z x) → z = (false,0) := by
      unfold m
      decide
    refine ⟨G,⟨(true,0),(false,1),?_⟩,fun z => h _ z.property,fun t => h _ (center G t)⟩
    change m (true,0) (false,1) ≠ m (false,1) (true,0)
    unfold m
    decide
  · exact ⟨⟨((1,0) : Int × Int),fun x => z2TorusGrp.mul x (1,0),fun _ => rfl,
      fun x => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)⟩,
      by intro h; exact absurd (congrArg Prod.fst h) (by decide)⟩
  · let a : MapToKA2 z2Grp z2Ab := ⟨and,by intro g; cases g <;> rfl,by intro g; cases g <;> rfl,
      by dsimp only [z2Grp, z2Ab]; decide⟩
    refine ⟨a,?_⟩
    rintro ⟨b,h,e⟩
    have u := e true true
    change true = xor (b true) (xor (b false) (b true)) at u
    change b false = false at h
    rw [h] at u
    generalize b true = t at u
    cases t <;> contradiction
  · let a : ProdSelfMap z2Grp z2Ab :=
      ⟨nerveId _,fun x y z => xor (and x y) z, by intro g; cases g <;> rfl,
        by intro g; cases g <;> rfl, by dsimp only [z2Grp, z2Ab]; decide⟩
    refine ⟨a,?_,rfl,?_,?_⟩
    · have h : (fun x y z : Bool => xor (and x y) (xor (and x y) z)) =
          (fun _ _ z : Bool => z) := by
        funext x y z
        cases x <;> cases y <;> cases z <;> rfl
      have extP (u v : ProdSelfMap z2Grp z2Ab) (h1 : u.onBase = v.onBase)
          (h2 : u.onFiber = v.onFiber) : u = v := by
        cases u
        cases v
        congr
      exact extP _ _ rfl h
    · intro z; cases z <;> rfl
    · rintro ⟨_,b,h,e⟩
      have u := e true true false
      change true = xor (b true) (xor (b false) (b true)) at u
      change b false = false at h
      rw [h] at u
      generalize b true = t at u
      cases t <;> contradiction
