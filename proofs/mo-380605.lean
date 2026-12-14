import OMAStatements.S_mo_380605
import Mathlib

/-!
Adjoin the closure of w to the stratum with v removed. Excision and naturality
factor the boundary through that remainder. For the final example use empty cells
and a pointed group with nonzero elements only in degree one.
-/

open OMA.S_mo_380605 in
theorem OMA.solution : type_of% @OMA.S_mo_380605.main := by
  classical
  have cell {X : Type} {T : ClosedSpace X} (S : CellStratification X T) (w : S.Idx) :
      IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)) := by
    have sub : ∀ x, S.cell w x → openCompl S (S.codim w + 1) x := by
      rintro x hx ⟨u,hu,he⟩
      exact S.cell_disj_higher w u hu x ⟨hx,he⟩
    exact ⟨sub, S.cl w, S.cl_closed w, fun x =>
      ⟨fun h => ⟨S.cell_sub_cl w x h,sub x h⟩, fun h => by
        by_contra hn
        exact h.2 (S.boundary_codim w x h.1 hn)⟩⟩
  have op {X : Type} {T : ClosedSpace X} (S : CellStratification X T) (p) :
      OMA.S_mo_380605.IsOpen T (openCompl S p) := by
    simpa [OMA.S_mo_380605.IsOpen,openCompl] using S.stratum_closed p
  have cu {X : Type} {T : ClosedSpace X} {A B U : X → Prop}
      (a : IsClosedIn T A U) (b : IsClosedIn T B U) :
      IsClosedIn T (OMA.S_mo_380605.Union A B) U := by
    obtain ⟨ha,C,hC,e⟩ := a
    obtain ⟨hb,D,hD,f⟩ := b
    refine ⟨fun x h => Or.elim h (ha x) (hb x), _, T.closed_union hC hD, ?_⟩
    intro x
    change A x ∨ B x ↔ (C x ∨ D x) ∧ U x
    rw [e,f]
    tauto
  have vanish {X : Type} {T : ClosedSpace X} (L : LocalCohomology X T) (i : ℕ)
      {R V Y Z U W D C P : X → Prop}
      (hr : IsClosedIn T R U) (hv : IsClosedIn T V U) (hd : Disj R V)
      (hy : IsClosedIn T Y U) (hz : IsClosedIn T Z U) (s : OMA.S_mo_380605.Sub X Y Z)
      (hc : IsClosedIn T C W) (hp : IsClosedIn T P W) (t : OMA.S_mo_380605.Sub X C P)
      (e : OMA.S_mo_380605.Union R V = Y) (ew : Diff U Y = W) (ep : Diff Z Y = P)
      (hdc : IsClosedIn T D U) (rd : OMA.S_mo_380605.Sub X R D)
      (dz : OMA.S_mo_380605.Sub X D Z) (ec : Diff D R = C)
      (hu : OMA.S_mo_380605.IsOpen T U) (hw : OMA.S_mo_380605.IsOpen T W)
      (x : (L.H i C W).Carrier) :
      (L.prRight (i+1) hr hv hd).toFun (e.symm ▸ (L.delta i hy hz s).toFun
        (ep.symm ▸ ew.symm ▸ (L.push i hc hp t).toFun x)) = (L.H (i+1) V U).zero := by
    subst P W C Y
    have rY : OMA.S_mo_380605.Sub X R (OMA.S_mo_380605.Union R V) := fun _ h => Or.inl h
    have inc : OMA.S_mo_380605.Sub X (Diff U (OMA.S_mo_380605.Union R V)) (Diff U R) :=
      fun _ h => ⟨h.1,fun a => h.2 (Or.inl a)⟩
    have ho : OMA.S_mo_380605.IsOpen T (Diff U R) := by
      obtain ⟨_,K,hk,ek⟩ := hr
      have eq : (fun x => ¬ Diff U R x) = OMA.S_mo_380605.Union (fun x => ¬ U x) K := by
        funext x
        apply propext
        change (¬ (U x ∧ ¬ R x)) ↔ ¬ U x ∨ K x
        rw [ek]
        tauto
      unfold OMA.S_mo_380605.IsOpen
      rw [eq]
      exact T.closed_union hu hk
    have hc' : IsClosedIn T (Diff D R) (Diff U R) := by
      obtain ⟨a,K,k,h⟩ := hdc
      refine ⟨fun x hx => ⟨a x hx.1,hx.2⟩, K,k,fun x => ?_⟩
      exact (and_congr (h x) Iff.rfl).trans and_assoc
    have ei : Inter (Diff D R) (Diff U (OMA.S_mo_380605.Union R V)) = Diff D R :=
      funext fun a => propext ⟨fun h => h.1, fun h => ⟨h,hc.1 a h⟩⟩
    have lift : ∃ y, ei ▸ (L.res i ho hw inc hc').toFun y = x := by
      refine ⟨(L.excInv i ho hw inc hc' hc.1).toFun (ei.symm ▸ x), ?_⟩
      rw [L.res_excInv]
      have cancel {A B : X → Prop} (e : A = B) (z : (L.H i B (Diff U (OMA.S_mo_380605.Union R V))).Carrier) :
          (e ▸ (e.symm ▸ z : (L.H i A (Diff U (OMA.S_mo_380605.Union R V))).Carrier)) = z := by
        cases e
        rfl
      exact cancel ei x
    obtain ⟨y, rfl⟩ := lift
    have nat := L.delta_nat i hr hdc rd hy hz s rY dz hc' hc hp t ho hw inc ei y
    change (L.prRight (i+1) hr hv hd).toFun ((L.delta i hy hz s).toFun _) = _
    rw [← nat]
    exact L.prRight_pushLeft _ hr hv hd hy _
  refine ⟨?_, ?_, ?_⟩
  · intro X T S L v w h hnot
    have dis : Disj (S.cell v) (S.cl w) :=
      fun x hx => hnot (S.cl_cell_dichotomy v w ⟨x,hx⟩)
    let p := S.codim w
    let U := openCompl S (p+2)
    let Y := Diff (stratum S (p+1)) (stratum S (p+2))
    let R := Diff Y (S.cell v)
    have hv : IsClosedIn T (S.cell v) U := by
      have a := cell S v
      rw [h] at a
      exact a
    have vy (x) (hx : S.cell v x) : Y x :=
      ⟨⟨v,h.ge,S.cell_sub_cl v x hx⟩,hv.1 x hx⟩
    have hr : IsClosedIn T R U := by
      refine ⟨fun _ a => a.1.2, _, S.stratum_without_closed (p+1) v, ?_⟩
      intro x
      constructor
      · rintro ⟨⟨⟨u,hu,he⟩,hn⟩,hnv⟩
        refine ⟨⟨u,hu,?_,he⟩,hn⟩
        intro e
        subst u
        have z := S.boundary_codim v x he hnv
        rw [h] at z
        exact hn z
      · rintro ⟨⟨u,hu,ne,he⟩,hn⟩
        refine ⟨⟨⟨u,hu,he⟩,hn⟩,fun a => ?_⟩
        have eq : S.codim u = p+1 := by
          by_contra e
          exact hn ⟨u,by omega,he⟩
        have b : S.cell u x := by
          by_contra e
          have z := S.boundary_codim u x he e
          rw [eq] at z
          exact hn z
        exact S.cell_disj (eq.trans h.symm) ne x ⟨b,a⟩
    have eq : OMA.S_mo_380605.Union R (S.cell v) = Y := by
      funext x
      apply propext
      exact ⟨fun a => a.elim (fun b => b.1) (vy x), fun a =>
        or_iff_not_imp_right.mpr fun b => ⟨a,b⟩⟩
    have mono (x) (a : stratum S (p+2) x) : stratum S (p+1) x := by
      obtain ⟨u,b,c⟩ := a
      exact ⟨u,by omega,c⟩
    have ew : Diff U Y = openCompl S (p+1) := by
      funext x
      apply propext
      exact ⟨fun a b => a.2 ⟨b,a.1⟩,fun a => ⟨fun b => a (mono x b),fun b => a b.1⟩⟩
    have ep : Diff (Diff (stratum S p) (stratum S (p+2))) Y =
        Diff (stratum S p) (stratum S (p+1)) := by
      funext x
      apply propext
      exact ⟨fun a => ⟨a.1.1,fun b => a.2 ⟨b,a.1.2⟩⟩,
        fun a => ⟨⟨a.1, fun b => a.2 (mono x b)⟩,fun b => a.2 b.1⟩⟩
    have ci (i j) : IsClosedIn T (Diff (stratum S i) (stratum S j)) (openCompl S j) :=
      ⟨fun _ a => a.2,_,S.stratum_closed i,fun _ => Iff.rfl⟩
    have sub : OMA.S_mo_380605.Sub X Y (Diff (stratum S p) (stratum S (p+2))) := by
      rintro x ⟨⟨u,b,c⟩,d⟩
      exact ⟨⟨u,by omega,c⟩,d⟩
    have sc : OMA.S_mo_380605.Sub X (S.cell w) (Diff (stratum S p) (stratum S (p+1))) :=
      fun x a => ⟨⟨w,le_rfl,S.cell_sub_cl w x a⟩,(cell S w).1 x a⟩
    have cl : IsClosedIn T (Inter (S.cl w) U) U :=
      ⟨fun _ a => a.2,_,S.cl_closed w,fun _ => Iff.rfl⟩
    have dd : Disj R (S.cell v) := fun _ a => a.1.2 a.2
    refine ⟨dis,cell S w,ci p (p+1),ci (p+1) (p+2),ci p (p+2),hr,hv,dd,eq,sc,sub,ew,ep,?_⟩
    intro x
    refine vanish L p hr hv dd (ci (p+1) (p+2)) (ci p (p+2)) sub (cell S w) (ci p (p+1)) sc eq ew ep (cu hr cl) (fun _ a => Or.inl a) ?_ ?_
      (op S _) (op S _) x
    · rintro z (a|a)
      · exact sub z a.1
      · exact ⟨⟨w,le_rfl,a.1⟩,a.2⟩
    · funext z
      apply propext
      constructor
      · rintro ⟨a,b⟩
        have c := a.resolve_left b
        by_contra e
        exact b ⟨⟨S.boundary_codim w z c.1 e,c.2⟩,fun d => dis z ⟨d,c.1⟩⟩
      · intro a
        exact ⟨Or.inr ⟨S.cell_sub_cl w z a, fun b => (sc z a).2 (mono z b)⟩,
          fun b => (sc z a).2 b.1.1⟩
  · intro X T S L v w h ne
    have d := S.cell_disj h.symm ne.symm
    have c := cell S w
    have b := cell S v
    rw [h] at b
    have s : OMA.S_mo_380605.Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w+1)) := by
      intro x a
      by_contra e
      exact d x ⟨by
          by_contra t
          exact e (S.boundary_codim w x a.1 t),by
          by_contra t
          have z := S.boundary_codim v x a.2 t
          rw [h] at z
          exact e z⟩
    refine ⟨s, ?_, c,b,d,cu c b,?_,op S _,?_,?_,?_⟩
    · intro z f g x
      rw [z _ (T.closed_inter (S.cl_closed w) (S.cl_closed v)) s (f.toFun x), g.map_zero]
    · simpa [OMA.S_mo_380605.IsOpen] using T.closed_empty
    · exact ⟨fun _ _ => trivial,_,S.cl_closed w,fun _ => ⟨fun a => ⟨a,trivial⟩,fun a => a.1⟩⟩
    · funext x
      apply propext
      exact ⟨fun a => by
        by_contra t
        exact a.2 (S.boundary_codim w x a.1 t), fun a => ⟨S.cell_sub_cl w x a,c.1 x a⟩⟩
    · intro x
      exact L.prRight_pushLeft _ c b d (cu c b) _
  · let T : ClosedSpace Empty := ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ _ => trivial⟩
    let S : CellStratification Empty T :=
      { Idx := Bool
        codim := fun _ => 0
        cell := fun _ _ => False
        cl := fun _ _ => False
        cl_closed := fun _ => trivial
        cell_sub_cl := fun _ x => nomatch x
        boundary_codim := fun _ x => nomatch x
        cell_disj_higher := fun _ _ _ x => nomatch x
        cell_disj := fun _ _ x => nomatch x
        cl_cell_dichotomy := fun _ _ _ x => nomatch x
        stratum_closed := fun _ => trivial
        stratum_without_closed := fun _ _ => trivial }
    let B (i : ℕ) : AbGroup := ⟨i = 1 → Bool, fun _ => false⟩
    let L : LocalCohomology Empty T :=
      { H := fun i _ _ => B i
        push := fun i {_ _ _} _ _ _ => ⟨fun _ => (B i).zero,rfl⟩
        push_comp := by intros; rfl
        res := fun _ {_ _ _} _ _ _ _ => ⟨id,rfl⟩
        excInv := fun _ {_ _ _} _ _ _ _ _ => ⟨id,rfl⟩
        res_excInv := by intros; rfl
        prRight := fun i {_ _ _} _ _ _ => ⟨fun _ => (B i).zero,rfl⟩
        prRight_pushLeft := by intros; rfl
        delta := fun i {_ _ _} _ _ _ => ⟨fun _ => (B (i+1)).zero,rfl⟩
        delta_nat := by intros; rfl }
    have cl (A : Empty → Prop) : IsClosedIn T A (fun _ => True) :=
      ⟨fun _ _ => trivial,A,trivial,fun _ => ⟨fun a => ⟨a,trivial⟩,fun a => a.1⟩⟩
    refine ⟨Empty,T,S,L,true,false,rfl,rfl,(by decide : true ≠ false),?_,⟨id,rfl⟩,
      cl _,cl _,cl _,fun _ => rfl,fun _ => true,?_⟩
    · intro Y _ _ y
      exact funext fun h => nomatch h
    · intro e
      exact (by decide : true ≠ false) (congrFun e rfl)
