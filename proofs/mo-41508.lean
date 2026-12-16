import OMAStatements.S_mo_41508
import Mathlib

/-!
The projections determine each coaction, so the total structures reduce to
ordinary families of rings and modules. A map to the empty space obstructs
zero morphisms in variable spaces. Over a fixed space the operations are
pointwise. Prove continuity of pairs by taking unions of open rectangles.
-/

open OMA.S_mo_41508 in
theorem OMA.solution : type_of% @OMA.S_mo_41508.main := by
  have ce {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
    cases f
    cases g
    exact (ContMap.mk.injEq ..).mpr (funext h)
  have pair {T W Z : TopSp} (f : ContMap T W) (g : ContMap T Z)
      (V : (prodTop W Z).Carrier → Prop) (hv : (prodTop W Z).IsOpen V) :
      T.IsOpen (fun x => V (f.fn x, g.fn x)) := by
    let S := fun U : T.Carrier → Prop => T.IsOpen U ∧ ∀ x, U x → V (f.fn x, g.fn x)
    have h := T.isOpen_sUnion S (fun _ hu => hu.1)
    have e : (fun x => ∃ U, S U ∧ U x) = (fun x => V (f.fn x, g.fn x)) := by
      funext x
      apply propext
      constructor
      · rintro ⟨U, hU, hx⟩
        exact hU.2 x hx
      · intro hx
        obtain ⟨U, W', hu, hw, h1, h2, hs⟩ := hv _ hx
        exact ⟨fun y => U (f.fn y) ∧ W' (g.fn y),
          ⟨T.isOpen_inter _ _ (f.continuous _ hu) (g.continuous _ hw),
            fun y hy => hs _ hy.1 hy.2⟩, h1, h2⟩
    exact e ▸ h
  let cp {T W Z : TopSp} (f : ContMap T W) (g : ContMap T Z) : ContMap T (prodTop W Z) :=
    ⟨fun x => (f.fn x, g.fn x), pair f g⟩
  let term (X : TopSp) : ContMap X ptTop := by
    refine ⟨fun _ => PUnit.unit, fun U _ => ?_⟩
    have h := X.isOpen_sUnion (fun V => U PUnit.unit ∧ V = fun _ => True)
      (fun V hv => hv.2.symm ▸ X.isOpen_univ)
    convert h using 1
    funext x
    apply propext
    exact ⟨fun hu => ⟨_, ⟨hu, rfl⟩, trivial⟩, fun ⟨_, hu, _⟩ => hu.1⟩
  have ct {X : TopSp} (f : ContMap X ptTop) : f = term X := ce (fun _ => rfl)
  let zeroMod (A : AssocRing) : LeftMod A :=
    ⟨⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
    have e := congrArg (A.add (A.neg a)) h
    rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg a), A.add_neg,
      A.zero_add, A.zero_add] at e
    exact e
  have mz {A B : AbGrp} (f : A.Carrier → B.Carrier)
      (hf : ∀ a b, f (A.add a b) = B.add (f a) (f b)) : f A.zero = B.zero := by
    apply cancel B (a := f A.zero)
    rw [← hf, A.zero_add, B.add_comm _ B.zero, B.zero_add]
  have mn {A B : AbGrp} (f : A.Carrier → B.Carrier)
      (hf : ∀ a b, f (A.add a b) = B.add (f a) (f b)) (x : A.Carrier) :
      f (A.neg x) = B.neg (f x) := by
    apply cancel B (a := f x)
    rw [← hf, A.add_neg, B.add_neg, mz f hf]
  have swap (A : AbGrp) (a b c d : A.Carrier) :
      A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
    rw [A.add_assoc, ← A.add_assoc b, A.add_comm b, A.add_assoc c, A.add_assoc]
  let lc {A : AssocRing} {M N P : LeftMod A} (g : LeftModHom N P)
      (f : LeftModHom M N) : LeftModHom M P :=
    ⟨fun x => g.fn (f.fn x), fun x y => by rw [f.map_add, g.map_add],
      fun r x => by rw [f.map_smul, g.map_smul]⟩
  let li {A : AssocRing} (M : LeftMod A) : LeftModHom M M :=
    ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro B X C
    exact ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit, B.term_uniq _⟩
  · intro B X Y
    have pc {A P Q Z : B.Obj} (f : B.Hom A P) (g : B.Hom A Q) (t : B.Hom Z A) :
        B.comp (B.pair f g) t = B.pair (B.comp f t) (B.comp g t) := by
      apply B.pair_uniq
      · rw [B.comp_assoc, B.fst_pair]
      · rw [B.comp_assoc, B.snd_pair]
    let build (a : B.Hom Y X) : CartLeftComod B X Y := by
      refine ⟨B.pair a (B.id Y), B.snd_pair _ _, ?_⟩
      simp only [CartCat.diag, pc, ← B.comp_assoc, B.fst_pair, B.snd_pair, B.id_comp, B.comp_id]
    refine ⟨fun M => B.comp (B.fst X Y) M.coact, build, fun M => ?_, fun a => B.fst_pair _ _⟩
    have h := B.pair_uniq _ _ M.coact rfl M.counit_act
    cases M
    simp only [build, CartLeftComod.mk.injEq]
    exact h.symm
  · let diag (X : TopSp) := cp (idCont X) (idCont X)
    let pack (R : RingedTopSp) : TotMonoid :=
      ⟨R.space, fun x => (R.ring x).toAbGrp, diag R.space, term R.space, rfl, rfl,
       fun x => (R.ring x).mul, fun x => (R.ring x).one,
       fun x a b c _ _ => (R.ring x).mul_assoc a b c,
       fun x a _ _ => (R.ring x).one_mul a, fun x a _ _ => (R.ring x).mul_one a,
       fun x => (R.ring x).mul_add, fun x => (R.ring x).add_mul⟩
    have sur : Function.Surjective pack := by
      rintro ⟨X, F, d, t, hl, hr, m, o, ha, ho, hm, hd, he⟩
      have ed : d = diag X := ce fun x => Prod.ext
        (congrArg (fun f => ContMap.fn f x) hr) (congrArg (fun f => ContMap.fn f x) hl)
      subst d
      have et := ct t
      subst t
      exact ⟨⟨X, fun x => ⟨F x, o x, m x, fun a b c => ha x a b c rfl rfl,
        fun a => ho x a rfl rfl, fun a => hm x a rfl rfl, hd x, he x⟩⟩, rfl⟩
    let unpack (T : TotMonoid) : RingedTopSp :=
      ⟨T.space, fun x =>
        let h : x = (T.comul.fn x).1 := congrArg (fun f => ContMap.fn f x) T.right_counit.symm
        let k : x = (T.comul.fn x).2 := congrArg (fun f => ContMap.fn f x) T.left_counit.symm
        ⟨T.fiber x, T.one x, fun a b => T.mul x (h ▸ a) (k ▸ b),
          fun a b c => T.mul_assoc x a b c h k, fun a => T.one_mul x a h k,
          fun a => T.mul_one x a h k,
          fun a b c => by
            have tr (z : T.space.Carrier) (e : x = z) :
                (e ▸ (T.fiber x).add b c : (T.fiber z).Carrier) =
                (T.fiber z).add (e ▸ b) (e ▸ c) := by subst z; rfl
            rw [tr _ k, T.mul_add],
          fun a b c => by
            have tr (z : T.space.Carrier) (e : x = z) :
                (e ▸ (T.fiber x).add a b : (T.fiber z).Carrier) =
                (T.fiber z).add (e ▸ a) (e ▸ b) := by subst z; rfl
            rw [tr _ h, T.add_mul]⟩⟩
    refine ⟨unpack, pack, fun T => ?_, fun _ => rfl⟩
    obtain ⟨R, rfl⟩ := sur T
    rfl
  · intro R
    let pack (M : VarMod R) : TotLeftMod R :=
      ⟨M.space, fun y => (M.mod y).toAbGrp, cp M.baseMap (idCont M.space), rfl,
        fun y => (M.mod y).smul, fun y m _ => (M.mod y).one_smul m,
        fun y r s m _ => (M.mod y).mul_smul r s m,
        fun y => (M.mod y).smul_add, fun y => (M.mod y).add_smul⟩
    have sur : Function.Surjective pack := by
      rintro ⟨X, F, d, h, m, ho, hm, ha, hb⟩
      let f := compCont (fstTop R.space X) d
      have ex : ∃ f : ContMap X R.space, d = cp f (idCont X) :=
        ⟨f, ce fun x => Prod.ext rfl (congrArg (fun g => ContMap.fn g x) h)⟩
      obtain ⟨g, rfl⟩ := ex
      exact ⟨⟨X, g, fun y => ⟨F y, m y, fun a => ho y a rfl,
        fun r s a => hm y r s a rfl, ha y, hb y⟩⟩, rfl⟩
    let unpack (T : TotLeftMod R) : VarMod R :=
      ⟨T.space, compCont (fstTop _ _) T.coact, fun y =>
        let h : y = (T.coact.fn y).2 := congrArg (fun f => ContMap.fn f y) T.counit_act.symm
        ⟨T.fiber y, fun r m => T.act y r (h ▸ m), fun m => T.one_act y m h,
          fun r s m => T.mul_act y r s m h,
          fun r m n => by
            have tr (z : T.space.Carrier) (e : y = z) :
                (e ▸ (T.fiber y).add m n : (T.fiber z).Carrier) =
                (T.fiber z).add (e ▸ m) (e ▸ n) := by subst z; rfl
            rw [tr _ h]
            exact T.act_add y r _ _,
          fun r s m => T.add_act y r s (h ▸ m)⟩⟩
    refine ⟨unpack, pack, fun T => ?_, fun _ => rfl⟩
    obtain ⟨M, rfl⟩ := sur T
    rfl
  · intro R C M N h
    have no (f : VarModHom M N) := h ⟨f.map, f.overBase⟩
    exact ⟨no, fun P => no (P.zero M N)⟩
  · let E : TopSp := ⟨Empty, fun _ => True, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩
    let M : VarMod ptIntRingedSp := ⟨ptTop, idCont _, fun _ => zeroMod intRing⟩
    let N : VarMod ptIntRingedSp := ⟨E, term E, fun _ => zeroMod intRing⟩
    let C : CatOn (VarMod ptIntRingedSp) VarModHom :=
      ⟨fun X => ⟨idCont _, rfl, fun y => li (X.mod y)⟩,
       fun g f => ⟨compCont g.map f.map, ce (fun _ => rfl),
         fun y => lc (g.fiberHom (f.map.fn y)) (f.fiberHom y)⟩,
       fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    have no (f : VarModHom M N) : False := Empty.elim (f.map.fn PUnit.unit)
    refine ⟨C, ⟨M, N, no⟩, fun P => no (P.zero M N), ?_⟩
    rintro ⟨Z, h, k⟩
    exact no (C.comp (h N).choose (k M).choose)
  · intro R Y a
    let C : CatOn (FiberModObj R a) FiberModHom :=
      ⟨fun X => ⟨fun y => li (X.mod y)⟩,
       fun g f => ⟨fun y => lc (g.fiberHom y) (f.fiberHom y)⟩,
       fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    have fe {X Z : FiberModObj R a} {f g : FiberModHom X Z}
        (h : ∀ y x, (f.fiberHom y).fn x = (g.fiberHom y).fn x) : f = g := by
      cases f
      cases g
      apply (FiberModHom.mk.injEq ..).mpr
      funext y
      have lext {A : AssocRing} {M N : LeftMod A} (u v : LeftModHom M N)
          (e : u.fn = v.fn) : u = v := by
        cases u
        cases v
        exact (LeftModHom.mk.injEq ..).mpr e
      exact lext _ _ (funext (h y))
    let z (X Z : FiberModObj R a) : FiberModHom X Z :=
      ⟨fun y => ⟨fun _ => (Z.mod y).zero, fun _ _ => ((Z.mod y).zero_add _).symm,
        fun r _ => (mz (A := (Z.mod y).toAbGrp) (B := (Z.mod y).toAbGrp)
          ((Z.mod y).smul r) ((Z.mod y).smul_add r)).symm⟩⟩
    let plus {X Z : FiberModObj R a} (f g : FiberModHom X Z) : FiberModHom X Z :=
      ⟨fun y => ⟨fun x => (Z.mod y).add ((f.fiberHom y).fn x) ((g.fiberHom y).fn x),
        fun x w => by rw [(f.fiberHom y).map_add, (g.fiberHom y).map_add]; exact swap _ _ _ _ _,
        fun r x => by rw [(f.fiberHom y).map_smul, (g.fiberHom y).map_smul, (Z.mod y).smul_add]⟩⟩
    let minus {X Z : FiberModObj R a} (f : FiberModHom X Z) : FiberModHom X Z :=
      ⟨fun y => ⟨fun x => (Z.mod y).neg ((f.fiberHom y).fn x),
        fun x w => by
          let B := (Z.mod y).toAbGrp
          rw [(f.fiberHom y).map_add]
          apply cancel B (a := B.add ((f.fiberHom y).fn x) ((f.fiberHom y).fn w))
          rw [B.add_neg, swap, B.add_neg, B.add_neg, B.zero_add],
        fun r x => by
          rw [(f.fiberHom y).map_smul]
          exact (mn (A := (Z.mod y).toAbGrp) (B := (Z.mod y).toAbGrp)
            ((Z.mod y).smul r) ((Z.mod y).smul_add r) _).symm⟩⟩
    let Z : FiberModObj R a := ⟨fun _ => zeroMod _⟩
    refine ⟨C, ⟨⟨z, @plus, @minus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, Z, ?_, ?_⟩
    · intro X W f g h
      exact fe fun y x => (W.mod y).add_assoc _ _ _
    · intro X W f g
      exact fe fun y x => (W.mod y).add_comm _ _
    · intro X W f
      exact fe fun y x => (W.mod y).zero_add _
    · intro X W f
      exact fe fun y x => (W.mod y).add_neg _
    · intro X W V g
      exact fe fun y _ => mz (A := (W.mod y).toAbGrp) (B := (V.mod y).toAbGrp)
        _ (g.fiberHom y).map_add
    · intros
      rfl
    · intro X W V g f h
      exact fe fun y _ => (g.fiberHom y).map_add _ _
    · intros
      rfl
    · intro X
      refine ⟨z Z X, fun f => fe fun y x => ?_⟩
      exact mz (A := (Z.mod y).toAbGrp) (B := (X.mod y).toAbGrp) _ (f.fiberHom y).map_add
    · exact fun X => ⟨z X Z, fun _ => fe fun _ _ => rfl⟩
  · refine ⟨fun R => R.val.ring (R.property.symm ▸ (PUnit.unit : ptTop.Carrier)),
      fun A => ⟨⟨ptTop, fun _ => A⟩, rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨X, F⟩, h⟩
    change X = ptTop at h
    subst X
    rfl
  · intro A B
    refine ⟨fun M => M.val.bimod (M.property.symm ▸ (PUnit.unit : ptTop.Carrier)),
      fun N => ⟨⟨ptTop, idCont _, idCont _, fun _ => N⟩, rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨X, f, g, F⟩, h⟩
    change X = ptTop at h
    subst X
    rfl
  · intro W Z X T a b f g h
    let k (x : T.Carrier) : (fiberProdTop a b).Carrier :=
      ⟨(f.fn x, g.fn x), congrArg (fun u => ContMap.fn u x) h⟩
    refine ⟨⟨k, ?_⟩, rfl, rfl, ?_⟩
    · rintro U ⟨V, hv, hu⟩
      have e : (fun x => U (k x)) = (fun x => V (f.fn x, g.fn x)) :=
        funext fun x => propext (hu (k x))
      rw [e]
      exact pair f g V hv
    · intro u e d
      exact ce fun x => Subtype.ext (Prod.ext (congrArg (fun v => ContMap.fn v x) e)
        (congrArg (fun v => ContMap.fn v x) d))
  · exact ⟨fiberProdFst _ _, ⟨fun _ => ⟨(PUnit.unit, PUnit.unit), rfl⟩, fun _ _ => trivial⟩,
      ce fun _ => rfl, ce fun _ => rfl⟩
