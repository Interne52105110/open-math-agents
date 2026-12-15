import OMAStatements.S_mo_125594
import Mathlib

/-!
Split a total arrow into its vertical and cartesian factors.
The mixed restriction law then gives functoriality. The lifted covers
are covering by transitivity, so ordinary gluing includes base gluing.
-/

open OMA.S_mo_125594 in
theorem OMA.solution : type_of% @OMA.S_mo_125594.main := by
  intro D K C J lift
  have cov (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d) (hs : K.covers d S) :
      J.covers ⟨d,c⟩ (projPullbackSieve C c S) := by
    obtain ⟨R, hr, sub⟩ := lift d c S hs
    apply J.transitive R _ hr
    intro x h hh
    have e : (projPullbackSieve C c S).pullback h = Sieve.top _ x := by
      have extS (A B : Sieve (totalCat C) x) (eq : @A.mem = @B.mem) : A = B := by
        cases A
        cases B
        congr 1
      apply extS
      funext y g
      exact propext ⟨fun _ => trivial, fun _ => S.downward g.base h.base (sub h hh)⟩
    rw [e]
    exact J.top_mem x
  refine ⟨cov, fun _ _ u c R => J.pullback_stable R (cartesianLift C u c),
    fun _ a R => J.pullback_stable R (verticalMor C a), ?_⟩
  let T := totalCat C
  have extH {x y : T.Obj} {f g : TotalHom C x y}
      (e : f.base = g.base) (k : f.fib = g.fib) : f = g := by
    cases f
    cases g
    congr 1
  let V {d : D.Obj} {a b : C.Obj0 d} (m : C.Mor1 d)
      (h : C.dom m = a) (k : C.cod m = b) : TotalHom C ⟨d,a⟩ ⟨d,b⟩ :=
    ⟨D.id d, m, h, k.trans (C.actObj_id b).symm⟩
  let B {d e : D.Obj} {a : C.Obj0 d} (u : D.Hom d e) (b : C.Obj0 e)
      (h : C.actObj u b = a) : TotalHom C ⟨d,a⟩ ⟨e,b⟩ :=
    ⟨u, C.idMor (C.actObj u b), (C.dom_idMor _).trans h, C.cod_idMor _⟩
  let tr (F : ∀ d, C.Obj0 d → Type) {d} {a b : C.Obj0 d} (h : a = b)
      (x : F d a) : F d b := h ▸ x
  let val (P : Presheaf T) := fun d a => P.val ⟨d,a⟩
  have vm (P : Presheaf T) {d} {a b : C.Obj0 d} (m : C.Mor1 d)
      (h : C.dom m = a) (k : C.cod m = b) (x : P.val ⟨d,b⟩) :
      tr (val P) h (P.map (verticalMor C m) (tr (val P) k.symm x)) = P.map (V m h k) x := by
    subst a b
    rfl
  have bm (P : Presheaf T) {d e} {a : C.Obj0 d} (u : D.Hom d e) (b : C.Obj0 e)
      (h : C.actObj u b = a) (x : P.val ⟨e,b⟩) :
      tr (val P) h (P.map (cartesianLift C u b) x) = P.map (B u b h) x := by
    subst a
    rfl
  have right (d : D.Obj) (m : C.Mor1 d) (b : C.Obj0 d) (h : C.cod m = b) :
      C.compMor m (C.idMor b) (h.trans (C.dom_idMor b).symm) = m := by
    subst b
    exact C.compMor_idMor m
  let F (P : Presheaf T) : InternalPresheaf C :=
    { val := val P
      resBase := fun {_ _} u {c} => P.map (cartesianLift C u c)
      resVert := fun m => P.map (verticalMor C m)
      resBase_id := by
        intro d c x
        refine (bm P _ _ (C.actObj_id c) x).trans ?_
        have e : B (D.id d) c (C.actObj_id c) = T.id ⟨d,c⟩ :=
          extH rfl (congrArg C.idMor (C.actObj_id c))
        exact (congrArg (fun g => P.map g x) e).trans (P.map_id x)
      resBase_comp := by
        intro d e f u v c x
        refine (bm P _ _ (C.actObj_comp u v c) x).trans ?_
        refine Eq.trans ?_ (P.map_comp (cartesianLift C u _) (cartesianLift C v c) x)
        refine congrArg (fun g => P.map g x) ?_
        refine extH rfl ?_
        dsimp only [T, totalCat, B, cartesianLift]
        simp only [C.actMor_idMor, C.actObj_comp]
        exact (right _ _ _ (C.cod_idMor _)).symm
      resVert_id := by
        intro d c x
        refine (vm P _ (C.dom_idMor c) (C.cod_idMor c) x).trans ?_
        exact P.map_id x
      resVert_comp := by
        intro d m n h x
        refine (vm P _ (C.dom_compMor m n h) (C.cod_compMor m n h) x).trans ?_
        have mid : tr (val P) h.symm (P.map (verticalMor C n) x) =
            P.map (V n h.symm rfl) x := vm P n h.symm rfl x
        change _ = P.map (verticalMor C m) (tr (val P) h.symm (P.map (verticalMor C n) x))
        rw [mid]
        refine Eq.trans ?_ (P.map_comp (verticalMor C m) (V n h.symm rfl) x)
        refine congrArg (fun g => P.map g x) ?_
        refine extH (D.id_comp _).symm ?_
        dsimp only [T, totalCat, V, verticalMor]
        simp only [C.actMor_id]
      resBase_resVert := by
        intro d e u m x
        refine (vm P _ (C.dom_actMor u m) (C.cod_actMor u m)
          (P.map (cartesianLift C u _) x)).trans ?_
        refine (P.map_comp (V _ (C.dom_actMor u m) (C.cod_actMor u m))
          (cartesianLift C u (C.cod m)) x).symm.trans ?_
        refine Eq.trans ?_ (P.map_comp (cartesianLift C u (C.dom m)) (verticalMor C m) x)
        refine congrArg (fun g => P.map g x) ?_
        refine extH ((D.id_comp u).trans (D.comp_id u).symm) ?_
        dsimp only [T, totalCat, V, verticalMor, cartesianLift]
        have l := C.idMor_compMor (C.actMor u m)
        have r := right _ _ _ (C.cod_actMor u m)
        simp only [C.dom_actMor] at l
        simp only [C.actMor_id]
        exact r.trans l.symm }
  have tt (Q : InternalPresheaf C) {d} {a b c : C.Obj0 d} (h : a = b) (k : b = c)
      (x : Q.val d a) : tr Q.val k (tr Q.val h x) = tr Q.val (h.trans k) x := by
    subst c b
    rfl
  have bt (Q : InternalPresheaf C) {d e} (u : D.Hom d e) {a b : C.Obj0 e}
      (h : a = b) (x : Q.val e a) :
      Q.resBase u (tr Q.val h x) = tr Q.val (congrArg (C.actObj u) h) (Q.resBase u x) := by
    subst b
    rfl
  let M (Q : InternalPresheaf C) {x y : T.Obj} (f : TotalHom C x y) (a : Q.val y.1 y.2) :=
    tr Q.val f.dom_eq (Q.resVert f.fib (tr Q.val f.cod_eq.symm (Q.resBase f.base a)))
  have vi (Q : InternalPresheaf C) {d} (c : C.Obj0 d) (x : Q.val d c) :
      tr Q.val (C.dom_idMor c) (Q.resVert (C.idMor c) (tr Q.val (C.cod_idMor c).symm x)) = x :=
    Q.resVert_id c x
  have vt (Q : InternalPresheaf C) {d} (m : C.Mor1 d) (x : Q.val d (C.cod m)) :
      M Q (verticalMor C m) x = Q.resVert m x := by
    exact congrArg (Q.resVert m) (Q.resBase_id x)
  let G (Q : InternalPresheaf C) : Presheaf T :=
    { val := fun x => Q.val x.1 x.2
      map := fun f => M Q f
      map_id := by
        intro x a
        have h : tr Q.val (C.actObj_id x.2) (Q.resBase (D.id x.1) a) = a := Q.resBase_id a
        have eq := congrArg (tr Q.val (C.cod_idMor x.2).symm) h
        rw [tt] at eq
        exact (congrArg (fun t => tr Q.val (C.dom_idMor x.2)
          (Q.resVert (C.idMor x.2) t)) eq).trans (vi Q x.2 a)
      map_comp := by
        intro x y z f g a
        let m := f.fib
        let n := C.actMor f.base g.fib
        have h : C.cod m = C.dom n :=
          f.cod_eq.trans ((congrArg (C.actObj f.base) g.dom_eq.symm).trans
            (C.dom_actMor f.base g.fib).symm)
        let b := Q.resBase g.base a
        have bc : tr Q.val (C.actObj_comp f.base g.base z.2)
            (Q.resBase (D.comp f.base g.base) a) = Q.resBase f.base b := Q.resBase_comp _ _ _
        have mix (w : Q.val y.1 (C.cod g.fib)) :
            tr Q.val (C.dom_actMor f.base g.fib) (Q.resVert n
              (tr Q.val (C.cod_actMor f.base g.fib).symm (Q.resBase f.base w))) =
            Q.resBase f.base (Q.resVert g.fib w) := Q.resBase_resVert _ _ _
        let w := tr Q.val (C.cod_actMor f.base g.fib).symm
          (Q.resBase f.base (tr Q.val g.cod_eq.symm b))
        have vc : tr Q.val (C.dom_compMor m n h) (Q.resVert (C.compMor m n h)
            (tr Q.val (C.cod_compMor m n h).symm w)) =
            Q.resVert m (tr Q.val h.symm (Q.resVert n w)) := Q.resVert_comp _ _ _ _
        have eq := congrArg (tr Q.val f.dom_eq) vc
        unfold w at eq
        simp only [bt, ← bc, tt] at eq
        change _ = tr Q.val f.dom_eq (Q.resVert m (tr Q.val f.cod_eq.symm
          (Q.resBase f.base (tr Q.val g.dom_eq (Q.resVert g.fib
            (tr Q.val g.cod_eq.symm b))))))
        simp only [bt, ← mix, ← bc, tt]
        exact eq }
  have inv (P : Presheaf T) : G (F P) = P := by
    have e : @(G (F P)).map = @P.map := by
      funext x y f a
      refine (vm P f.fib f.dom_eq f.cod_eq (P.map (cartesianLift C f.base y.2) a)).trans ?_
      refine (P.map_comp (V f.fib f.dom_eq f.cod_eq) (cartesianLift C f.base y.2) a).symm.trans ?_
      refine congrArg (fun g => P.map g a) ?_
      refine extH (D.id_comp _) ?_
      dsimp only [T, totalCat, V, cartesianLift]
      simp only [C.actMor_id]
      exact right _ _ _ f.cod_eq
    have extP (v : T.Obj → Type) (m n : ∀ {x y}, T.Hom x y → v y → v x)
        (i j k l) (h : @m = @n) :
        (⟨v,@m,i,j⟩ : Presheaf T) = ⟨v,@n,k,l⟩ := by subst n; rfl
    exact extP P.val @(G (F P)).map @P.map @(G (F P)).map_id @(G (F P)).map_comp @P.map_id @P.map_comp e
  refine ⟨F, G, inv, ?_, ?_⟩
  · intro Q
    have e : @(F (G Q)).resBase = @Q.resBase := by
      funext d e u c x
      exact vi Q _ (Q.resBase u x)
    have k : @(F (G Q)).resVert = @Q.resVert := by
      funext d m x
      exact vt Q m x
    have extQ (v : ∀ d, C.Obj0 d → Type)
        (b b' : ∀ {d e} (u : D.Hom d e) {c}, v e c → v d (C.actObj u c))
        (m m' : ∀ {d} (a : C.Mor1 d), v d (C.cod a) → v d (C.dom a))
        (i j l o p i' j' l' o' p') (h : @b = @b') (r : @m = @m') :
        (⟨v,@b,@m,i,j,l,o,p⟩ : InternalPresheaf C) = ⟨v,@b',@m',i',j',l',o',p'⟩ := by
      subst b' m'
      rfl
    let R := F (G Q)
    exact extQ Q.val @R.resBase @Q.resBase @R.resVert @Q.resVert @R.resBase_id @R.resBase_comp @R.resVert_id
      @R.resVert_comp @R.resBase_resVert @Q.resBase_id @Q.resBase_comp @Q.resVert_id
      @Q.resVert_comp @Q.resBase_resVert e k
  · intro P
    constructor
    · intro h
      have s : IsSheaf J (G (F P)) := by rw [inv]; exact h
      exact ⟨fun d c S hs => s ⟨d,c⟩ _ (cov d c S hs), fun d c => s ⟨d,c⟩⟩
    · intro h
      rw [← inv P]
      exact fun x => h.2 x.1 x.2
