import OMAStatements.S_mo_301412
import Mathlib

/-!
Describe a section of the induced torsor by its H-coordinate relative to
each local point of P. Coordinates glue pointwise. The ratio of two such
coordinates is independent of the point, so glues to a section of H.
The canonical projection from P then has structure group the kernel.
-/

open OMA.S_mo_301412 in
theorem OMA.solution : type_of% @OMA.S_mo_301412.main := by
  classical
  intro C J F G H E hH hF P
  let X := P.total
  let Y := H.toSheaf
  have sep {U : C.Obj} (S : Sieve C U) (hs : J.cov U S) (a b : Y.sec U)
      (e : ∀ {V} (f : C.Hom V U), S.mem f → Y.res f a = Y.res f b) : a = b := by
    obtain ⟨_, _, hu⟩ := Y.glue S hs (fun f _ => Y.res f b)
      (fun f _ u => (Y.res_comp u f b).symm)
    exact (hu a e).trans (hu b (fun _ _ => rfl)).symm
  have trans {U : C.Obj} (x y : X.sec U) := P.simply_trans x y rfl
  let d {U : C.Obj} (x y : X.sec U) := Classical.choose (trans x y)
  have hd {U : C.Obj} (x y : X.sec U) : P.act x (d x y) = y :=
    (Classical.choose_spec (trans x y)).1
  have uniq {U : C.Obj} (x y : X.sec U) (g : G.toSheaf.sec U)
      (e : P.act x g = y) : g = d x y := (Classical.choose_spec (trans x y)).2 g e
  have dr {U V : C.Obj} (f : C.Hom V U) (x y : X.sec U) :
      d (X.res f x) (X.res f y) = G.toSheaf.res f (d x y) := by
    apply Eq.symm
    apply uniq
    exact (P.act_res f x _).symm.trans (congrArg (X.res f) (hd x y))
  have dc {U : C.Obj} (x y z : X.sec U) :
      d x z = G.mul (d x y) (d y z) := by
    symm
    apply uniq
    rw [← P.act_mul, hd, hd]
  let A (U : C.Obj) := ∀ {V : C.Obj}, C.Hom V U → X.sec V → Y.sec V
  let Q (U : C.Obj) := {q : A U //
    (∀ {V W} (f : C.Hom V U) (x : X.sec V) (u : C.Hom W V),
      Y.res u (q f x) = q (C.comp f u) (X.res u x)) ∧
    (∀ {V} (f : C.Hom V U) (x y : X.sec V),
      q f x = H.mul (E.π.map (d x y)) (q f y))}
  let r {U V : C.Obj} (f : C.Hom V U) (q : Q U) : Q V :=
    ⟨fun g x => q.val (C.comp f g) x, by
      constructor
      · intro B D g x u
        rw [q.property.1, C.comp_assoc]
      · intro B g x y
        exact q.property.2 _ x y⟩
  have extQ {U : C.Obj} (a b : Q U)
      (e : ∀ {V} (f : C.Hom V U) (x : X.sec V), a.val f x = b.val f x) : a = b := by
    apply Subtype.ext
    funext V f x
    exact e f x
  have glueQ {U : C.Obj} (S : Sieve C U) (hs : J.cov U S)
      (q : ∀ {V} (f : C.Hom V U), S.mem f → Q V)
      (hq : ∀ {V W} (f : C.Hom V U) (hf : S.mem f) (u : C.Hom W V),
        r u (q f hf) = q (C.comp f u) (S.down u hf)) :
      ∃ a : Q U, (∀ {V} (f : C.Hom V U) (hf : S.mem f), r f a = q f hf) ∧
        ∀ b : Q U, (∀ {V} (f : C.Hom V U) (hf : S.mem f), r f b = q f hf) → b = a := by
    let l {V : C.Obj} (f : C.Hom V U) (hf : S.mem f) (x : X.sec V) :=
      (q f hf).val (C.id V) x
    have lr {V W} (f : C.Hom V U) (hf : S.mem f) (x : X.sec V) (u : C.Hom W V) :
        Y.res u (l f hf x) = l (C.comp f u) (S.down u hf) (X.res u x) := by
      unfold l
      rw [(q f hf).property.1, C.id_comp, ← hq]
      change _ = (q f hf).val (C.comp u (C.id W)) _
      rw [C.comp_id]
    have localGlue {V} (f : C.Hom V U) (x : X.sec V) :
        ∃ a : Y.sec V, ∀ {W} (u : C.Hom W V) (hu : S.mem (C.comp f u)),
          Y.res u a = l (C.comp f u) hu (X.res u x) := by
      obtain ⟨a, ha, _⟩ := Y.glue (pullbackSieve C S f) (J.cov_pullback f hs)
        (fun u hu => l (C.comp f u) hu (X.res u x)) (by
          intro W Z u hu v
          change S.mem (C.comp f u) at hu
          rw [lr (C.comp f u) hu (X.res u x) v, X.res_comp]
          have eq {T} (i j : C.Hom T U) (e : i = j) (hi : S.mem i) (hj : S.mem j)
              (z : X.sec T) : l i hi z = l j hj z := by subst j; rfl
          exact eq _ _ (C.comp_assoc f u v) _ _ _)
      exact ⟨a, ha⟩
    let a : A U := fun f x => Classical.choose (localGlue f x)
    have ha {V W} (f : C.Hom V U) (x : X.sec V) (u : C.Hom W V)
        (hu : S.mem (C.comp f u)) :
        Y.res u (a f x) = l (C.comp f u) hu (X.res u x) :=
      Classical.choose_spec (localGlue f x) u hu
    have ar {V W} (f : C.Hom V U) (x : X.sec V) (u : C.Hom W V) :
        Y.res u (a f x) = a (C.comp f u) (X.res u x) := by
      apply sep _ (J.cov_pullback (C.comp f u) hs)
      intro Z v hv
      change S.mem (C.comp (C.comp f u) v) at hv
      rw [← Y.res_comp, ha _ _ v hv]
      revert hv
      rw [C.comp_assoc, ← X.res_comp]
      intro h
      exact ha f x _ h
    have ac {V} (f : C.Hom V U) (x y : X.sec V) :
        a f x = H.mul (E.π.map (d x y)) (a f y) := by
      apply sep _ (J.cov_pullback f hs)
      intro W u hu
      change S.mem (C.comp f u) at hu
      rw [ha f x u hu, H.res_mul, ha f y u hu, ← E.π.nat, ← dr]
      exact (q (C.comp f u) hu).property.2 (C.id W) (X.res u x) (X.res u y)
    refine ⟨⟨a, ar, ac⟩, ?_, ?_⟩
    · intro V f hf
      apply extQ
      intro W u x
      change a (C.comp f u) x = _
      have h := ha (C.comp f u) x (C.id W) (S.down (C.id W) (S.down u hf))
      rw [Y.res_id, X.res_id] at h
      unfold l at h
      rw [← hq _ (S.down u hf) (C.id W), ← hq f hf u] at h
      change a _ x = (q f hf).val (C.comp u (C.comp (C.id W) (C.id W))) x at h
      rw [C.comp_id, C.comp_id] at h
      exact h
    · intro b hb
      apply extQ
      intro V f x
      change b.val f x = a f x
      apply sep _ (J.cov_pullback f hs)
      intro W u hu
      change S.mem (C.comp f u) at hu
      rw [b.property.1, ha f x u hu]
      unfold l
      rw [← hb _ hu]
      change _ = b.val (C.comp (C.comp f u) (C.id W)) _
      rw [C.comp_id]
  let B : Sheaf J := {
    sec := Q
    res := r
    res_id := by
      intro U q
      apply extQ
      intro V f x
      change q.val (C.comp (C.id U) f) x = _
      rw [C.id_comp]
    res_comp := by
      intro U V W g f q
      apply extQ
      intro Z u x
      change q.val (C.comp (C.comp f g) u) x = q.val (C.comp f (C.comp g u)) x
      rw [C.comp_assoc]
    glue := glueQ }
  let p {U : C.Obj} (x : X.sec U) : Q U :=
    ⟨fun f y => E.π.map (d y (X.res f x)), by
      constructor
      · intro V W f y u
        change Y.res u (E.π.map (d y (X.res f x))) =
          E.π.map (d (X.res u y) (X.res (C.comp f u) x))
        rw [← E.π.nat, X.res_comp, dr]
      · intro V f y z
        change E.π.map (d y (X.res f x)) =
          H.mul (E.π.map (d y z)) (E.π.map (d z (X.res f x)))
        rw [dc y z (X.res f x), E.π.map_mul]⟩
  have pn {U V} (f : C.Hom V U) (x : X.sec U) : p (X.res f x) = r f (p x) := by
    apply extQ
    intro W u y
    change E.π.map (d y (X.res u (X.res f x))) = E.π.map (d y (X.res (C.comp f u) x))
    rw [X.res_comp]
  let m {U : C.Obj} (a : Q U) (h : Y.sec U) : Q U :=
    ⟨fun f x => H.mul (a.val f x) (Y.res f h), by
      constructor
      · intro V W f x u
        change Y.res u (H.mul (a.val f x) (Y.res f h)) =
          H.mul (a.val (C.comp f u) (X.res u x)) (Y.res (C.comp f u) h)
        rw [H.res_mul, a.property.1, Y.res_comp]
      · intro V f x y
        change H.mul (a.val f x) (Y.res f h) =
          H.mul (E.π.map (d x y)) (H.mul (a.val f y) (Y.res f h))
        rw [a.property.2 f x y, H.mul_assoc]⟩
  have mn {U V} (f : C.Hom V U) (a : Q U) (h : Y.sec U) :
      r f (m a h) = m (r f a) (Y.res f h) := by
    apply extQ
    intro W u x
    change H.mul (a.val (C.comp f u) x) (Y.res (C.comp f u) h) =
      H.mul (a.val (C.comp f u) x) (Y.res u (Y.res f h))
    rw [Y.res_comp]
  have pm {U} (x : X.sec U) (g : G.toSheaf.sec U) :
      p (P.act x g) = m (p x) (E.π.map g) := by
    apply extQ
    intro V f y
    change E.π.map (d y (P.total.res f (P.act x g))) =
      H.mul (E.π.map (d y (X.res f x))) (Y.res f (E.π.map g))
    rw [P.act_res, ← E.π.nat, ← E.π.map_mul]
    apply congrArg (E.π.map (U := V))
    symm
    apply uniq
    rw [← P.act_mul, hd]
  have mo {U} (a : Q U) : m a (H.one U) = a := by
    apply extQ
    intro V f x
    change H.mul (a.val f x) (H.toSheaf.res f (H.one U)) = _
    rw [H.res_one, H.mul_one]
  let S (U : C.Obj) : Sieve C U :=
    { mem := fun {V} _ => Nonempty (X.sec V)
      down := fun u h => Nonempty.map (X.res u) h }
  have mono {U} (s t : Sieve C U) (hs : J.cov U s)
      (e : ∀ {V} (f : C.Hom V U), s.mem f → t.mem f) : J.cov U t := by
    apply J.cov_trans hs
    intro V f hf
    have top {R : Sieve C V} (h : ∀ {W} (u : C.Hom W V), R.mem u) :
        R = topSieve C V := by
      cases R with
      | mk mem down =>
        have hm : @mem = (fun {W} (_ : C.Hom W V) => True) := by
          funext W u
          exact propext (iff_true_intro (h u))
        subst mem
        rfl
    rw [top (R := pullbackSieve C t f) (fun u => t.down u (e f hf))]
    exact J.cov_top V
  have cover (U : C.Obj) : J.cov U (S U) := by
    apply mono _ _ (P.locally_split (U := U) PUnit.unit)
    rintro V f ⟨x, _⟩
    exact ⟨x⟩
  have cancel {U} (a b c : Y.sec U) (e : H.mul a b = H.mul a c) : b = c := by
    have h := congrArg (H.mul (H.inv a)) e
    rwa [← H.mul_assoc, ← H.mul_assoc, H.inv_mul, H.one_mul, H.one_mul] at h
  have simple {U} (a b : Q U) :
      ∃ h : Y.sec U, m a h = b ∧ ∀ k : Y.sec U, m a k = b → k = h := by
    let l {V} (f : C.Hom V U) (hf : (S U).mem f) :=
      H.mul (H.inv (a.val f (Classical.choice (show Nonempty (X.sec V) from hf)))) (b.val f (Classical.choice (show Nonempty (X.sec V) from hf)))
    have hl {V} (f : C.Hom V U) (hf : (S U).mem f) (x : X.sec V) :
        H.mul (a.val f x) (l f hf) = b.val f x := by
      unfold l
      rw [a.property.2 f x (Classical.choice (show Nonempty (X.sec V) from hf)), H.mul_assoc,
        ← H.mul_assoc (a.val f (Classical.choice (show Nonempty (X.sec V) from hf))), H.mul_inv, H.one_mul]
      exact (b.property.2 f x (Classical.choice (show Nonempty (X.sec V) from hf))).symm
    obtain ⟨h, hh, hu⟩ := Y.glue (S U) (cover U) l (by
      intro V W f hf u
      let x : X.sec V := Classical.choice (show Nonempty (X.sec V) from hf)
      apply cancel (a.val (C.comp f u) (X.res u x))
      rw [hl (C.comp f u) ((S U).down u hf) (X.res u x), ← a.property.1,
        ← H.res_mul, hl f hf x, b.property.1])
    refine ⟨h, ?_, ?_⟩
    · apply extQ
      intro V f x
      change H.mul (a.val f x) (Y.res f h) = _
      rw [hh f ⟨x⟩, hl f ⟨x⟩ x]
    · intro k hk
      apply hu
      intro V f hf
      let x : X.sec V := Classical.choice (show Nonempty (X.sec V) from hf)
      apply cancel (a.val f x)
      rw [hl f hf x]
      exact congrArg (fun q : Q U => q.val f x) hk
  let T : TorsorOver H (terminalSheaf J) := {
    total := B
    proj := { map := fun _ => PUnit.unit, nat := fun _ _ => rfl }
    act := m
    act_one := mo
    act_mul := by
      intro U a g h
      apply extQ
      intro V f x
      change Q U at a
      change H.mul (H.mul (a.val f x) (Y.res f g)) (Y.res f h) =
        H.mul (a.val f x) (H.toSheaf.res f (H.mul g h))
      rw [H.mul_assoc, H.res_mul]
    act_res := mn
    proj_act := fun _ _ => rfl
    simply_trans := fun a b _ => simple a b
    locally_split := by
      intro U z
      apply mono _ _ (cover U)
      rintro V f ⟨x⟩
      exact ⟨p x, rfl⟩ }
  obtain ⟨t, ⟨ht⟩⟩ := hH T
  exact hF T t ht {
    total := P.total
    proj := { map := p, nat := pn }
    act := fun x g => P.act x (E.ι.map g)
    act_one := by intro U x; rw [E.ι.map_one, P.act_one]
    act_mul := by
      intro U x g h
      rw [P.act_mul, E.ι.map_mul]
    act_res := by
      intro U V f x g
      rw [P.act_res, E.ι.nat]
    proj_act := by
      intro U x g
      change p (P.act x (E.ι.map g)) = p x
      rw [pm, (E.exact (E.ι.map g)).mpr ⟨g, rfl⟩, mo]
    simply_trans := by
      intro U x y e
      change p x = p y at e
      obtain ⟨_, _, hu⟩ := simple (p x) (p y)
      have eq := (hu (E.π.map (d x y)) (by rw [← pm, hd])).trans
        (hu (H.one U) ((mo _).trans e)).symm
      obtain ⟨g, hg⟩ := (E.exact (d x y)).mp eq
      refine ⟨g, ?_, fun k hk => E.ι_inj _ _ ((uniq x y (E.ι.map k) hk).trans hg.symm)⟩
      rw [hg, hd]
    locally_split := by
      intro U z
      change Q U at z
      apply J.cov_trans (cover U)
      rintro V f ⟨x⟩
      obtain ⟨h, hh, _⟩ := simple (p x) (r f z)
      apply mono _ _ (E.π_epi h)
      rintro W u ⟨g, hg⟩
      refine ⟨P.act (X.res u x) g, ?_⟩
      change p (P.act (X.res u x) g) = B.res (C.comp f u) z
      rw [B.res_comp]
      change p (P.act (X.res u x) g) = r u (r f z)
      change E.π.map g = Y.res u h at hg
      rw [← hh, mn, pm, pn, hg] }
