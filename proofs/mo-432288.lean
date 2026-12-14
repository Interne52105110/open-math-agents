import OMAStatements.S_mo_432288
import Mathlib

/-!
Use the two universal properties to test maps on differentials. Compose semilinear
maps over inverse automorphisms to obtain linear maps. The final example uses the zero ring.
-/

open OMA.S_mo_432288 in
theorem OMA.solution : type_of% @OMA.S_mo_432288.main := by
  have mz {A : CommRingObj} {M N : ModObj A} (f : ModHom M N) :
      f.toFun M.zero = N.zero := by
    have e := f.map_add M.zero M.zero
    rw [M.zero_add] at e
    have a := congrArg (N.add (N.neg (f.toFun M.zero))) e
    rw [← N.add_assoc,N.add_left_neg,N.zero_add] at a
    exact a.symm
  let comp {A : CommRingObj} {M N P : ModObj A} (g : ModHom N P) (f : ModHom M N) :
      ModHom M P := ⟨fun x => g.toFun (f.toFun x),
        by intros; rw [f.map_add,g.map_add], by intros; rw [f.map_smul,g.map_smul]⟩
  let ident {A : CommRingObj} (M : ModObj A) : ModHom M M :=
    ⟨id,fun _ _ => rfl,fun _ _ => rfl⟩
  have dext {k A : CommRingObj} {ι : AlgHom k A} (O : KahlerDiff k A ι)
      {N : ModObj A} (f g : ModHom O.mod N)
      (h : ∀ a, f.toFun (O.d.toFun a) = g.toFun (O.d.toFun a)) :
      ∀ x, f.toFun x = g.toFun x := by
    let D : KDeriv k A ι N := ⟨fun a => g.toFun (O.d.toFun a),
      by intros; rw [O.d.map_add,g.map_add],
      by intros; rw [O.d.map_mul,g.map_add,g.map_smul,g.map_smul],
      by intros; rw [O.d.map_base,mz]⟩
    exact fun x => (O.lift_uniq N D f h x).trans (O.lift_uniq N D g (fun _ => rfl) x).symm
  have pext {k A B : CommRingObj} {ι : AlgHom k A} (O : KahlerDiff k A ι)
      {a : AlgHom A B} (P : BaseChange a O.mod) {N : ModObj B} (f g : ModHom P.mod N)
      (h : ∀ t, f.toFun (P.unit.toFun (O.d.toFun t)) = g.toFun (P.unit.toFun (O.d.toFun t))) :
      ∀ x, f.toFun x = g.toFun x := by
    let u (l : ModHom P.mod N) : ModHom O.mod (restrictMod a N) :=
      ⟨fun x => l.toFun (P.unit.toFun x), by
        intro x y
        rw [P.unit.map_add]
        exact l.map_add _ _, by
        intro r x
        rw [P.unit.map_smul]
        exact l.map_smul _ _⟩
    exact fun x => (P.lift_uniq N (u g) f (dext O (u f) (u g) h) x).trans
      (P.lift_uniq N (u g) g (fun _ => rfl) x).symm
  have diff {k A : CommRingObj} {ι : AlgHom k A} (O : KahlerDiff k A ι)
      (a : AlgHom A A) (ha : ∀ c, a.toFun (ι.toFun c) = ι.toFun c) :
      ∃ f : ModHom O.mod (restrictMod a O.mod), ∀ t, f.toFun (O.d.toFun t) = O.d.toFun (a.toFun t) := by
    let D : KDeriv k A ι (restrictMod a O.mod) :=
      ⟨fun t => O.d.toFun (a.toFun t), by intros; rw [a.map_add,O.d.map_add]; rfl,
        by intros; rw [a.map_mul,O.d.map_mul]; rfl, by intros; rw [ha,O.d.map_base]; rfl⟩
    exact ⟨O.lift _ D,O.lift_comp _ D⟩
  have twist {A : CommRingObj} {M N P : ModObj A} {a b : AlgHom A A}
      (h : ∀ r, b.toFun (a.toFun r) = r) (g : ModHom N (restrictMod b P))
      (f : ModHom M (restrictMod a N)) :
      ∃ l : ModHom M P, ∀ x, l.toFun x = g.toFun (f.toFun x) := by
    refine ⟨⟨fun x => g.toFun (f.toFun x), ?_, ?_⟩,fun _ => rfl⟩
    · intro x y
      rw [f.map_add]
      exact g.map_add _ _
    · intro r x
      rw [f.map_smul]
      exact (g.map_smul (a.toFun r) _).trans (congrArg (fun s => P.smul s _) (h r))
  refine ⟨?_, ?_, ?_⟩
  · intro k A ι O G P
    choose D hd using fun g => diff O (G.pull g) (G.pull_base g)
    have one : ∀ x, (D G.one).toFun x = x := by
      let f : ModHom O.mod O.mod := ⟨(D G.one).toFun,(D G.one).map_add,by
        intro r x
        rw [(D G.one).map_smul]
        change O.mod.smul ((G.pull G.one).toFun r) _ = _
        rw [G.pull_one]⟩
      exact dext O f (ident _) (fun a => (hd _ a).trans (congrArg O.d.toFun (G.pull_one a)))
    have mul (g h) : ∀ x, (D (G.mul g h)).toFun x = (D h).toFun ((D g).toFun x) := by
      let f : ModHom O.mod (restrictMod (G.pull (G.mul g h)) O.mod) :=
        ⟨fun x => (D h).toFun ((D g).toFun x), by
          intro x y
          rw [(D g).map_add]
          exact (D h).map_add _ _, by
          intro r x
          rw [(D g).map_smul]
          exact ((D h).map_smul ((G.pull g).toFun r) _).trans
            (congrArg (fun s => O.mod.smul s _) (G.pull_mul g h r).symm)⟩
      apply dext O (D _) f
      intro t
      dsimp only [f]
      rw [hd,hd,hd,G.pull_mul]
    have lc (g) (r) : (G.pull g).toFun ((G.pull (G.inv g)).toFun r) = r := by
      rw [← G.pull_mul,G.inv_mul_cancel,G.pull_one]
    choose φ hφ using fun g => twist (lc g) (P g).unit (D (G.inv g))
    let ψ (g) := (P g).lift O.mod (D g)
    have hp (g x) : (ψ g).toFun ((P g).unit.toFun x) = (D g).toFun x :=
      (P g).lift_comp _ _ _
    let d (g) : O.mod.carrier → O.mod.carrier := (D g).toFun
    have dm (g h x) : d (G.mul g h) x = d h (d g x) := mul g h x
    have dinv (g x) : d g (d (G.inv g) x) = x := by
      rw [← dm,G.inv_mul_cancel]
      exact one _
    have left (g x) : (ψ g).toFun ((φ g).toFun x) = x := by
      rw [hφ]
      exact (hp g _).trans (dinv g x)
    have right (g) : ∀ x, (φ g).toFun ((ψ g).toFun x) = x := by
      apply pext O (P g) (comp (φ g) (ψ g)) (ident _)
      intro a
      change (φ g).toFun ((ψ g).toFun _) = _
      rw [hp]
      refine (hφ g _).trans (congrArg (P g).unit.toFun ?_)
      change d (G.inv g) (d g _) = _
      rw [← dm,G.mul_inv_cancel]
      exact one _
    refine ⟨φ,ψ,left,right,fun g a => (hp _ _).trans (hd g a),?_,?_,?_,?_,?_,?_,?_⟩
    · intro g a
      rw [hφ,hd]
    · intro x
      rw [hp,one]
    · intro x
      exact (congrArg (φ G.one).toFun ((hp G.one x).trans (one x)).symm).trans (right _ _)
    · intro g h x
      rw [hp,hp]
      exact (mul g h x).trans (congrArg (D h).toFun (hp g x).symm)
    · intro g h x
      have cp (z) :
          (cocyclePullback G P g h (φ g)).toFun ((P h).unit.toFun z) =
          (P (G.mul g h)).unit.toFun ((D (G.inv g)).toFun z) := by
        unfold cocyclePullback
        dsimp only
        rw [(P h).lift_comp]
        dsimp only
        erw [hφ,(P g).lift_comp]
      rw [hφ h]
      erw [cp]
      have inj (a b) (e : (ψ (G.mul g h)).toFun a = (ψ (G.mul g h)).toFun b) : a = b :=
        (right _ a).symm.trans ((congrArg (φ _).toFun e).trans (right _ b))
      apply inj
      rw [left]
      symm
      refine (hp _ _).trans ?_
      change d (G.mul g h) (d (G.inv g) (d (G.inv h) x)) = x
      rw [dm,dinv,dinv]
    · intro g f e
      apply pext O (P g) f (ψ g)
      intro a
      rw [e,hp,hd]
    · intro g f e x
      exact (right g _).symm.trans (congrArg (φ g).toFun (e x))
  · intro k H A B i j p s a b ab ba aj ap pk O W P S l hl hr
    have bj (c) : b.toFun (j.toFun c) = j.toFun c := by
      exact (congrArg b.toFun (aj c)).symm.trans (ba _)
    obtain ⟨D,hD⟩ := diff W a aj
    obtain ⟨E,hE⟩ := diff W b bj
    obtain ⟨DE,hDE⟩ := twist ab D E
    have de (x) : D.toFun (E.toFun x) = x := by
      rw [← hDE]
      apply dext W DE (ident _)
      intro t
      rw [hDE,hE,hD,ab]
      rfl
    let d (q : AlgHom A B) (h : ∀ c, ∃ t, q.toFun (i.toFun c) = j.toFun t) :
        KDeriv k A i (restrictMod q W.mod) :=
      ⟨fun x => W.d.toFun (q.toFun x),by intros; rw [q.map_add,W.d.map_add]; rfl,
        by intros; rw [q.map_mul,W.d.map_mul]; rfl,by
          intro c
          obtain ⟨t,ht⟩ := h c
          rw [ht,W.d.map_base]; rfl⟩
    have sk (c) : ∃ t, s.toFun (i.toFun c) = j.toFun t := by
      obtain ⟨t,ht⟩ := pk c
      exact ⟨t,by rw [← ap,ht,aj]⟩
    let F := P.lift W.mod (O.lift _ (d p pk))
    let J := S.lift W.mod (O.lift _ (d s sk))
    have fl (x) : F.toFun (l.toFun x) = x := hr x
    have ff (x) : F.toFun (P.unit.toFun (O.d.toFun x)) = W.d.toFun (p.toFun x) := by
      unfold F
      rw [P.lift_comp,O.lift_comp]
    have jj (x) : J.toFun (S.unit.toFun (O.d.toFun x)) = W.d.toFun (s.toFun x) := by
      unfold J
      rw [S.lift_comp,O.lift_comp]
    let u : ModHom O.mod (restrictMod p (restrictMod a S.mod)) :=
      ⟨S.unit.toFun,S.unit.map_add,by
        intro r x
        rw [S.unit.map_smul]
        change S.mod.smul (s.toFun r) _ = S.mod.smul (a.toFun (p.toFun r)) _
        rw [ap]⟩
    let C := P.lift (restrictMod a S.mod) u
    have cc (x) : C.toFun (P.unit.toFun x) = S.unit.toFun x := P.lift_comp _ _ _
    let JC : ModHom P.mod (restrictMod a W.mod) :=
      ⟨fun x => J.toFun (C.toFun x), by intros; rw [C.map_add]; exact J.map_add _ _,
        by intro r x; rw [C.map_smul]; exact J.map_smul (a.toFun r) _⟩
    have jc : ∀ x, J.toFun (C.toFun x) = D.toFun (F.toFun x) := by
      apply pext O P JC (comp D F)
      intro t
      dsimp only [JC,comp]
      erw [cc,jj,ff,hD,ap]
    let L : ModHom W.mod (restrictMod a S.mod) :=
      ⟨fun x => C.toFun (l.toFun x),by intros; rw [l.map_add,C.map_add],
        by intros; rw [l.map_smul,C.map_smul]⟩
    obtain ⟨T,ht⟩ := twist ab L E
    refine ⟨comp T F,comp l J,?_,?_,?_⟩
    · apply pext O P (comp (comp l J) (comp T F)) (ident _)
      intro t
      dsimp only [comp,ident,id]
      rw [ht]
      change l.toFun (J.toFun (C.toFun (l.toFun _))) = _
      erw [jc,fl,de,ff,hl]
    · apply pext O S (comp (comp T F) (comp l J)) (ident _)
      intro t
      dsimp only [comp,ident,id]
      erw [fl,ht,jj,hE,← ap,ba]
      change C.toFun (l.toFun _) = _
      erw [hl,cc]
    · intro t
      exact congrArg l.toFun (jj t)
  · intro K
    let A : CommRingObj := ⟨Unit,(),(),fun _ _ => (),id,fun _ _ => (),
      by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,
      by intros; rfl,by intros; rfl,by intros; rfl⟩
    let i : AlgHom K.toCommRingObj A := ⟨fun _ => (),rfl,by intros; rfl,by intros; rfl⟩
    let a : AlgHom A A := ⟨id,rfl,by intros; rfl,by intros; rfl⟩
    let M : ModObj A := ⟨Unit,(),fun _ _ => (),id,fun _ _ => (),by intros; rfl,
      by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,
      by intros; rfl,by intros; rfl⟩
    have sz (N : ModObj A) (x) : N.smul A.zero x = N.zero := by
      have e := N.add_smul A.zero A.zero x
      change N.smul A.zero x = _ at e
      have t := congrArg (N.add (N.neg (N.smul A.zero x))) e
      rw [← N.add_assoc,N.add_left_neg,N.zero_add] at t
      exact t.symm
    have uniq (N : ModObj A) (x y : N.carrier) : x = y := by
      have z (w) : w = N.zero := (N.one_smul w).symm.trans (sz N w)
      exact (z x).trans (z y).symm
    let zero (N : ModObj A) : ModHom M N :=
      ⟨fun _ => N.zero,fun _ _ => uniq N _ _,fun _ _ => uniq N _ _⟩
    let O : KahlerDiff _ A i :=
      ⟨M,⟨fun _ => (),by intros; rfl,by intros; rfl,by intros; rfl⟩,
        fun N _ => zero N,fun N _ _ => uniq N _ _,fun N _ _ _ _ => uniq N _ _⟩
    let G : AlgAction _ A i :=
      ⟨Unit,(),fun _ _ => (),id,by intros; rfl,by intros; rfl,by intros; rfl,
        by intros; rfl,fun _ => a,by intros; rfl,by intros; rfl,by intros; rfl⟩
    let P (g : G.G) : BaseChange (G.pull g) O.mod :=
      ⟨M,⟨fun _ => (),by intros; rfl,by intros; rfl⟩,fun N _ => zero N,
        fun N _ _ => uniq N _ _,fun N _ _ _ _ => uniq N _ _⟩
    exact ⟨A,i,(),O,G,P,fun _ => (),fun _ => ident M,fun _ => ident M,
      fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
