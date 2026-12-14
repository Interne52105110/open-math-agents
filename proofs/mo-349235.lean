import OMAStatements.S_mo_349235
import Mathlib

/-!
Lift the action componentwise. Identify all torsors with one fixed fiber
using spans. Equalization gives independence of the span, hence a cone.
For the discrete pair any comparison would identify the two fibers.
-/

open OMA.S_mo_349235 in
theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  classical
  have bridge {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
      {R : ∀ P, GAction C G P → C.Hom P T → Prop} {A B E : GTorsor R}
      (f : TorsorIso A B) (g : TorsorIso A E) :
      ∃ h : TorsorIso B E, C.comp f.hom h.hom = g.hom := by
    have eqv : IsEquivariant B.act A.act f.inv.inv := by
      intro U a x
      have inj (u v : C.Hom U A.P) (e : C.comp u f.hom = C.comp v f.hom) : u = v := by
        have h := congrArg (fun z => C.comp z f.inv.inv) e
        rwa [C.assoc, C.assoc, f.inv.hom_inv, C.comp_id, C.comp_id] at h
      apply inj
      rw [C.assoc, f.inv.inv_hom, C.comp_id, f.equiv, C.assoc, f.inv.inv_hom, C.comp_id]
    refine ⟨⟨C.comp f.inv.inv g.hom, ⟨C.comp g.inv.inv f.hom, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [C.assoc, ← C.assoc g.hom, g.inv.hom_inv, C.id_comp, f.inv.inv_hom]
    · rw [C.assoc, ← C.assoc f.hom, f.inv.hom_inv, C.id_comp, g.inv.inv_hom]
    · rw [C.assoc, g.over, ← f.over, ← C.assoc, f.inv.inv_hom, C.id_comp]
    · intro U a x
      rw [← C.assoc, eqv, g.equiv, C.assoc]
    · rw [← C.assoc, f.inv.hom_inv, C.id_comp]
  constructor
  · intro I C G D L cf
    obtain ⟨o⟩ := cf.nonempty
    let a {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) :=
      L.lift (fun i => (D.act i).act g (C.comp x (L.proj i))) (by
        intro i j u
        rw [D.map_equiv u, C.assoc, L.comm])
    have proj {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) (i : I.Obj) :
        C.comp (a g x) (L.proj i) = (D.act i).act g (C.comp x (L.proj i)) :=
      L.lift_proj _ _ i
    let X : GAction C G L.pt := {
      act := a
      act_one := by
        intro U x
        apply L.lift_unique
        intro i
        rw [proj, (D.act i).act_one]
      act_mul := by
        intro U g h x
        apply L.lift_unique
        intro i
        rw [proj, proj, proj, (D.act i).act_mul]
      act_nat := by
        intro V U u g x
        apply L.lift_unique
        intro i
        rw [C.assoc, proj, proj, (D.act i).act_nat, C.assoc] }
    have hp (i : I.Obj) : IsEquivariant X (D.act i) (L.proj i) := fun g x => proj g x i
    refine ⟨X, hp, ?_, ?_⟩
    · intro Z hz U g x
      apply L.lift_unique
      intro i
      rw [hp i, hz i]
    intro T R
    refine ⟨fun _ _ _ _ h => h o, ?_, ?_⟩
    · intro A B b
      let f (i : I.Obj) : TorsorIso A.torsor B.torsor := (b.comp i).iso
      have same {i j : I.Obj} (u : I.Hom i j) : (f i).hom = (f j).hom := by
        have h := b.compat u
        change C.comp (f i).hom (C.id B.torsor.P) = C.comp (C.id A.torsor.P) (f j).hom at h
        rwa [C.comp_id, C.id_comp] at h
      have eq (i : I.Obj) : (f o).hom = (f i).hom := by
        obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := cf.span o i
        exact (same u).symm.trans (same v)
      refine ⟨⟨f o, ?_⟩, eq⟩
      apply L.lift_unique
      intro i
      rw [eq i, C.assoc]
      exact (b.comp i).comm
    · intro Y
      have cancel {i j : I.Obj} (u : I.Hom i j) {V : C.Obj}
          {x y : C.Hom (Y.obj j).torsor.P V}
          (e : C.comp (Y.trans u).hom x = C.comp (Y.trans u).hom y) : x = y := by
        have h := congrArg (fun z => C.comp (Y.trans u).inv.inv z) e
        rwa [← C.assoc, ← C.assoc, (Y.trans u).inv.inv_hom, C.id_comp, C.id_comp] at h
      have parallel {i j : I.Obj} (u v : I.Hom i j) : (Y.trans u).hom = (Y.trans v).hom := by
        obtain ⟨k, w, hw⟩ := cf.equalize u v
        apply cancel w
        rw [← Y.trans_comp, ← Y.trans_comp, hw]
      have ex (i : I.Obj) : ∃ f : TorsorIso (Y.obj o).torsor (Y.obj i).torsor,
          ∀ {k : I.Obj} (u : I.Hom k o) (v : I.Hom k i),
            C.comp (Y.trans u).hom f.hom = (Y.trans v).hom := by
        obtain ⟨j, ⟨s⟩, ⟨t⟩⟩ := cf.span o i
        obtain ⟨f, hf⟩ := bridge (Y.trans s) (Y.trans t)
        refine ⟨f, ?_⟩
        intro k u v
        obtain ⟨l, ⟨r⟩, ⟨w⟩⟩ := cf.span k j
        apply cancel r
        rw [← C.assoc, ← Y.trans_comp, ← Y.trans_comp, parallel (I.comp r u) (I.comp w s),
          parallel (I.comp r v) (I.comp w t), Y.trans_comp, Y.trans_comp, C.assoc, hf]
      choose f hf using ex
      have compat {i j : I.Obj} (u : I.Hom i j) :
          C.comp (f i).hom (Y.trans u).hom = (f j).hom := by
        obtain ⟨k, ⟨s⟩, ⟨t⟩⟩ := cf.span o i
        apply cancel s
        rw [← C.assoc, hf i s t, hf j s (I.comp t u), Y.trans_comp]
      let c (i : I.Obj) := C.comp (f i).hom (Y.obj i).map
      have hc {i j : I.Obj} (u : I.Hom i j) : C.comp (c i) (D.map u) = c j := by
        unfold c
        rw [C.assoc, ← Y.trans_map, ← C.assoc, compat]
      have he : IsEquivariant (Y.obj o).torsor.act X (L.lift c hc) := by
        intro U g x
        apply L.lift_unique
        intro i
        rw [C.assoc, L.lift_proj, hp i, C.assoc, L.lift_proj]
        unfold c
        rw [← C.assoc, (f i).equiv, (Y.obj i).map_equiv, C.assoc]
      refine ⟨⟨(Y.obj o).torsor, L.lift c hc, he⟩, ⟨⟨fun i =>
        ⟨f i, (L.lift_proj c hc i).symm⟩, ?_⟩⟩⟩
      intro i j u
      change C.comp (f i).hom (Y.trans u).hom = C.comp (C.id _) (f j).hom
      rw [C.id_comp, compat]
  · intro C G D L X hp T R A B h
    let obj : ∀ i : Bool, QuotObj R (D.act i)
      | false => A
      | true => B
    let ident (i : Bool) : TorsorIso (obj i).torsor (obj i).torsor :=
      ⟨C.id _, ⟨C.id _, C.id_comp _, C.id_comp _⟩, C.id_comp _,
        fun g x => by rw [C.comp_id, C.comp_id]⟩
    let tr {i j : Bool} (u : PLift (i = j)) : TorsorIso (obj i).torsor (obj j).torsor :=
      Eq.ndrec (motive := fun k => TorsorIso (obj i).torsor (obj k).torsor) (ident i) u.down
    let Y : TwoLimObj R D := {
      obj := obj
      trans := tr
      trans_map := by
        rintro i j ⟨e⟩
        cases e
        change C.comp (C.id _) (obj i).map = C.comp (obj i).map (D.map (boolCat.id i))
        rw [D.map_id, C.id_comp, C.comp_id]
      trans_id := fun _ => rfl
      trans_comp := by
        rintro i j k ⟨e⟩ ⟨d⟩
        cases e
        cases d
        exact (C.id_comp _).symm }
    refine ⟨Y, ?_⟩
    rintro Z ⟨b⟩
    obtain ⟨f, _⟩ := bridge (b.comp false).iso (b.comp true).iso
    exact h ⟨f⟩
