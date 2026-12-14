import OMAStatements.S_mo_501360
import Mathlib

/-!
A diagonal represents equality of two sections. For composition, first
equalize the images, then the original sections. Pull back each member
of a cover separately. The last example uses the allowed empty cover.
-/

open OMA.S_mo_501360 in
theorem OMA.solution : type_of% @OMA.S_mo_501360.main := by
  have crit {C : SiteData} {F G : PSh C} (f : PShHom F G) :
      IsSeparated f ↔ ∀ (T : C.Obj) (x y : F.sec T), f.app x = f.app y →
        ∃ (S : C.Obj) (p : C.Hom S T), C.IsClosedImm p ∧ F.res p x = F.res p y ∧
          ∀ (U : C.Obj) (u : C.Hom U T), F.res u x = F.res u y →
            ∃! a : C.Hom U S, C.comp a p = u := by
    constructor
    · intro h T x y e
      obtain ⟨S, p, hp, z, hz, hu⟩ := h T ⟨(x, y), e⟩
      have ex : z = F.res p x := congrArg (fun t => t.val.1) hz
      have ey : z = F.res p y := congrArg (fun t => t.val.2) hz
      refine ⟨S, p, hp, ex.symm.trans ey, ?_⟩
      intro U u eu
      obtain ⟨a, ha, uniq⟩ := hu U u (F.res u x) (Subtype.ext (Prod.ext rfl eu))
      refine ⟨a, ha.1, fun b hb => uniq b hb ?_⟩
      rw [ex, ← F.res_comp, hb]
    · rintro h T ⟨⟨x, y⟩, e⟩
      obtain ⟨S, p, hp, ep, hu⟩ := h T x y e
      refine ⟨S, p, hp, F.res p x, Subtype.ext (Prod.ext rfl ep), ?_⟩
      intro U u z hz
      have ex : z = F.res u x := congrArg (fun t => t.val.1) hz
      have ey : z = F.res u y := congrArg (fun t => t.val.2) hz
      obtain ⟨a, ha, uniq⟩ := hu U u (ex.symm.trans ey)
      exact ⟨a, ⟨ha, by rw [← F.res_comp, ha, ex]⟩, fun b hb _ => uniq b hb⟩
  have cancel {C : SiteData} {F G H : PSh C} (f : PShHom F G) (g : PShHom G H)
      (h : IsSeparated (pshComp f g)) : IsSeparated f :=
    (crit f).2 fun T x y e => (crit _).1 h T x y (congrArg g.app e)
  have term {C : SiteData} {F G : PSh C} (f : PShHom F G)
      (h : IsSeparated (toTerminal F)) : IsSeparated f :=
    (crit f).2 fun T x y _ => (crit _).1 h T x y rfl
  have base {C : SiteData} {F G D : PSh C} (f : PShHom F G) (g : PShHom D G)
      (h : IsSeparated f) : IsSeparated (fiberProdSnd f g) := by
    apply (crit _).2
    rintro T ⟨⟨x, z⟩, hx⟩ ⟨⟨y, w⟩, hy⟩ e
    change z = w at e
    subst w
    obtain ⟨S, p, hp, ep, hu⟩ := (crit f).1 h T x y (hx.trans hy.symm)
    exact ⟨S, p, hp, Subtype.ext (Prod.ext ep rfl),
      fun U u eu => hu U u (congrArg (fun t => t.val.1) eu)⟩
  refine ⟨fun _ _ _ _ => cancel, fun _ _ _ => term, ?_, ?_,
    fun _ _ _ _ => base, ?_, ?_, ?_, ?_⟩
  · rintro C F G f ⟨c, h⟩
    exact ⟨c, fun i => term _ (h i)⟩
  · intro C F G f h
    let j : PShHom F F := ⟨fun s => s, fun _ _ => rfl⟩
    have hj : RepIn (@C.IsOpenImm) j := by
      intro T s
      refine ⟨T, C.id T, C.open_id T, s, (F.res_id s).symm, ?_⟩
      intro U u x e
      exact ⟨u, ⟨C.comp_id u, e.symm⟩, fun a ha _ => (C.comp_id a).symm.trans ha⟩
    exact ⟨⟨Unit, fun _ => F, fun _ => j, fun _ => hj, fun T s =>
      ⟨Unit, fun _ => ⟨T, C.id T⟩, C.cover_id T, fun _ => ⟨(), s, (F.res_id s).symm⟩⟩⟩,
      fun _ => h⟩
  · rintro C F G D f g ⟨c, hc⟩
    let P := fiberProd f g
    let L (i : c.Idx) := fiberProd (pshComp (c.map i) f) g
    let j (i : c.Idx) : PShHom (L i) P :=
      { app := fun t => ⟨((c.map i).app t.val.1, t.val.2), t.property⟩
        nat := fun u t => Subtype.ext (Prod.ext ((c.map i).nat u t.val.1) rfl) }
    refine ⟨⟨c.Idx, L, j, ?_, ?_⟩, fun i => base _ g (hc i)⟩
    · rintro i T ⟨⟨x, z⟩, hx⟩
      change f.app x = g.app z at hx
      obtain ⟨S, p, hp, w, hw, hu⟩ := c.rep_open i T x
      have he : f.app ((c.map i).app w) = g.app (D.res p z) := by
        rw [hw, f.nat, g.nat, hx]
      refine ⟨S, p, hp, ⟨(w, D.res p z), he⟩, Subtype.ext (Prod.ext hw rfl), ?_⟩
      rintro U u ⟨⟨v, d⟩, _⟩ ev
      have e₁ : (c.map i).app v = F.res u x := congrArg (fun t => t.val.1) ev
      have e₂ : d = D.res u z := congrArg (fun t => t.val.2) ev
      obtain ⟨a, ha, uniq⟩ := hu U u v e₁
      refine ⟨a, ⟨ha.1, Subtype.ext (Prod.ext ha.2 ?_)⟩,
        fun b hb eb => uniq b hb (congrArg (fun t => t.val.1) eb)⟩
      change D.res a (D.res p z) = d
      rw [← D.res_comp, ha.1, e₂]
    · rintro T ⟨⟨x, z⟩, hx⟩
      change f.app x = g.app z at hx
      obtain ⟨ι, cov, hcov, ht⟩ := c.covers T x
      refine ⟨ι, cov, hcov, fun α => ?_⟩
      obtain ⟨i, w, hw⟩ := ht α
      refine ⟨i, ⟨(w, D.res (cov α).2 z), ?_⟩, Subtype.ext (Prod.ext hw rfl)⟩
      change f.app ((c.map i).app w) = g.app _
      rw [hw, f.nat, g.nat, hx]
  · intro C F G H f g hf hg
    apply (crit _).2
    intro T x y e
    obtain ⟨S, p, hp, ep, up⟩ := (crit g).1 hg T (f.app x) (f.app y) e
    obtain ⟨R, q, hq, eq, uq⟩ := (crit f).1 hf S (F.res p x) (F.res p y)
      (by rw [f.nat, f.nat, ep])
    refine ⟨R, C.comp q p, C.closed_comp hq hp, by rw [F.res_comp, F.res_comp, eq], ?_⟩
    intro U u eu
    obtain ⟨a, ha, ua⟩ := up U u (by rw [← f.nat, ← f.nat, eu])
    obtain ⟨b, hb, ub⟩ := uq U a (by rw [← F.res_comp, ← F.res_comp, ha, eu])
    exact ⟨b, (C.comp_assoc b q p).symm.trans ((congrArg (fun t => C.comp t p) hb).trans ha),
      fun d hd => ub d (ua _ ((C.comp_assoc d q p).trans hd))⟩
  · rintro C F G H f g ⟨c, hc⟩
    exact ⟨c, fun i => cancel _ g (hc i)⟩
  · let C : SiteData :=
      { Obj := Unit
        Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        comp_assoc := fun _ _ _ => rfl
        IsOpenImm := fun _ => True
        IsClosedImm := fun _ => False
        open_id := fun _ => trivial
        closed_comp := fun h _ => h
        IsCover := fun _ => True
        cover_id := fun _ => trivial }
    refine ⟨C, terminalPSh C, ⟨⟨Empty, Empty.elim, fun i => i.elim, fun i => i.elim,
      fun _ _ => ⟨Empty, Empty.elim, trivial, fun i => i.elim⟩⟩, fun i => i.elim⟩, ?_⟩
    intro h
    obtain ⟨_, _, hp, _⟩ := (crit _).1 h () () () rfl
    exact hp
