import OMAStatements.S_mo_496014
import Mathlib

/-!
Compare universal cocones in both directions. Conversely a singleton
diagram detects every weak isomorphism. Completion keeps the underlying
category and takes its entire groupoid of isomorphisms as flag.
-/

open OMA.S_mo_496014 in
theorem OMA.solution : type_of% @OMA.S_mo_496014.main := by
  have ce {J C : SmallCat} {D : OMA.S_mo_496014.Functor J C} {x : C.Obj}
      {a b : Cocone D x} (h : ∀ i, a.leg i = b.leg i) : a = b := by
    cases a
    cases b
    congr
    exact funext h
  let ident (C : SmallCat) (x : C.Obj) : CatIso C x x :=
    ⟨C.id x,C.id x,C.id_comp _,C.id_comp _⟩
  have col (F : FlaggedCat) (J : SmallCat) (D : OMA.S_mo_496014.Functor J F.C)
      (a b : F.G.toCat.Obj) (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) :
      WeakIso F a b := by
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    obtain ⟨f,_,hf⟩ := hc (F.flag.obj b)
    obtain ⟨g,_,hg⟩ := hd (F.flag.obj a)
    have back {x y : F.C.Obj} (s : Cocone D x) (t : Cocone D y)
        (u : F.C.Hom x y) (v : F.C.Hom y x)
        (hu : coconePostcomp u s = t) (hv : coconePostcomp v t = s)
        (h : IsBijective (fun w : F.C.Hom x x => coconePostcomp w s)) :
        F.C.comp v u = F.C.id x := by
      obtain ⟨k,hk,_⟩ := h
      rw [← hk (F.C.comp v u), ← hk (F.C.id x)]
      apply congrArg k
      apply ce
      intro i
      change F.C.comp (F.C.comp v u) (s.leg i) = F.C.comp (F.C.id x) (s.leg i)
      rw [F.C.assoc, F.C.id_comp]
      change (coconePostcomp v (coconePostcomp u s)).leg i = s.leg i
      rw [hu,hv]
    exact ⟨⟨f d,g c,back c d _ _ (hf d) (hg c) (hc _),back d c _ _ (hg c) (hf d) (hd _)⟩⟩
  have crit (F : FlaggedCat) : HasStrongUniqueColimits F ↔
      ∀ a b, WeakIso F a b → StrongIso F a b := by
    refine ⟨?_,fun h J D a b ha hb => h a b (col F J D a b ha hb)⟩
    rintro h a b ⟨e⟩
    let D : OMA.S_mo_496014.Functor terminalCat F.C :=
      ⟨fun _ => F.flag.obj a,fun _ => F.C.id _,fun _ => rfl,fun _ _ => (F.C.id_comp _).symm⟩
    have one (z : F.G.toCat.Obj) (i : CatIso F.C (F.flag.obj a) (F.flag.obj z)) :
        IsWeakColimit F D z := by
      refine ⟨⟨fun _ => i.toFun,fun _ => F.C.comp_id _⟩,fun x =>
        ⟨fun c => F.C.comp (c.leg ()) i.invFun,?_,?_⟩⟩
      · intro w
        change F.C.comp (F.C.comp w i.toFun) i.invFun = w
        rw [F.C.assoc,i.right_inv,F.C.comp_id]
      · intro c
        apply ce
        intro j
        cases j
        change F.C.comp (F.C.comp (c.leg ()) i.invFun) i.toFun = c.leg ()
        rw [F.C.assoc,i.left_inv,F.C.comp_id]
    exact h _ D a b (one a (ident _ _)) (one b e)
  have complete (F : FlaggedCat) (h : IsComplete F) :
      (∀ a b, StrongIso F a b ↔ WeakIso F a b) ∧ HasStrongUniqueColimits F := by
    have liftIso (a b) : WeakIso F a b → StrongIso F a b := by
      obtain ⟨g,_⟩ := h a b
      exact Nonempty.map g
    exact ⟨fun a b => ⟨Nonempty.map (flagOnIso F),liftIso a b⟩,(crit F).mpr liftIso⟩
  refine ⟨?_,col,crit,complete,?_,?_,?_⟩
  · rintro F a b ⟨e⟩
    refine ⟨⟨e.invFun _ (F.C.id _),e.toFun _ (F.C.id _),?_,?_⟩⟩
    · rw [← e.nat_inv,F.C.comp_id,e.left_inv]
    · rw [← e.nat_to,F.C.comp_id,e.right_inv]
  · exact fun _ _ inv h a b ha e => h a b ha ((inv a b e).mp ha)
  · intro F
    let C := F.C
    have ie {x y : C.Obj} {a b : CatIso C x y} (h : a.toFun = b.toFun) : a = b := by
      have g : a.invFun = b.invFun := by
        calc
          _ = C.comp a.invFun (C.comp b.toFun b.invFun) := by rw [b.right_inv,C.comp_id]
          _ = _ := by rw [← C.assoc,← h,a.left_inv,C.id_comp]
      cases a
      cases b
      congr
    let mul {x y z : C.Obj} (g : CatIso C y z) (f : CatIso C x y) : CatIso C x z :=
      ⟨C.comp g.toFun f.toFun,C.comp f.invFun g.invFun,by
        rw [C.assoc,← C.assoc g.invFun,g.left_inv,C.id_comp,f.left_inv],by
        rw [C.assoc,← C.assoc f.toFun,f.right_inv,C.id_comp,g.right_inv]⟩
    let G : OMA.S_mo_496014.Groupoid := {
      toCat := {
        Obj := C.Obj
        Hom := CatIso C
        id := ident C
        comp := mul
        id_comp := fun f => ie (C.id_comp f.toFun)
        comp_id := fun f => ie (C.comp_id f.toFun)
        assoc := fun h g f => ie (C.assoc h.toFun g.toFun f.toFun)
      }
      inv := fun f => ⟨f.invFun,f.toFun,f.right_inv,f.left_inv⟩
      inv_comp := fun f => ie f.left_inv
      comp_inv := fun f => ie f.right_inv
    }
    let H : FlaggedCat := ⟨G,C,⟨fun x => x,fun f => f.toFun,fun _ => rfl,fun _ _ => rfl⟩,
      fun x => ⟨x,⟨ident C x⟩⟩⟩
    let M : FlaggedMor F H := {
      onG := ⟨F.flag.obj,fun u => flagOnIso F u,fun x => ie (F.flag.map_id x),
        fun g f => ie (F.flag.map_comp g f)⟩
      onC := ⟨fun x => x,fun f => f,fun _ => rfl,fun _ _ => rfl⟩
      comm_obj := fun _ => rfl
      comm_map := fun _ => rfl
    }
    have hc : IsComplete H := fun _ _ => ⟨fun i => i,fun _ => rfl,fun _ => rfl⟩
    exact ⟨H,M,hc,⟨fun x => ⟨x,⟨ident C x⟩⟩,fun _ _ =>
      ⟨fun f => f,fun _ => rfl,fun _ => rfl⟩⟩,complete H hc⟩
  · have no : ¬ StrongIso nonCompleteFlagged false true := by
      rintro ⟨e⟩
      exact Bool.false_ne_true (show PLift (false = true) from e).down
    have yes : WeakIso nonCompleteFlagged false true := ⟨ident terminalCat ()⟩
    have uniq : ¬ HasStrongUniqueColimits nonCompleteFlagged :=
      fun h => no ((crit _).mp h _ _ yes)
    have emp (b : Bool) : IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) b := by
      refine ⟨⟨fun i => Empty.elim i,fun f => Empty.elim f⟩,fun _ =>
        ⟨fun _ => (),fun _ => rfl,fun _ => ce (fun i => Empty.elim i)⟩⟩
    exact ⟨fun h => uniq (complete _ h).2,uniq,emp false,emp true,yes,no⟩
