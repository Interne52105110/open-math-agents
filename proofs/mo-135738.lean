import OMAStatements.S_mo_135738
import Mathlib

/-!
Scaling a Moore path to unit length and back gives the two maps on morphisms.
A point with no states can identify two states in a Moore coequalizer.
Its flow has no states, so a distinguishing map survives in flows.
-/

open OMA.S_mo_135738 in
theorem OMA.solution : type_of% @OMA.S_mo_135738.main := by
  refine ⟨?_, ?_, ?_⟩
  · let F (X : MooreDSpace) (Y : MultipointedDSpace) (f : DSpaceHom (normalize X) Y) :
        MooreDSpaceHom X (denormalize Y) :=
      { toFun := f.toFun
        continuous_toFun := f.continuous_toFun
        map_states := f.map_states
        map_paths := by
          intro p hp
          let r := Reparam.scale zero_lt_one p.len_pos
          let s := Reparam.scale p.len_pos zero_lt_one
          refine ⟨_, f.map_paths (p.toUnit r) ⟨p, hp, r, rfl⟩, s, ?_⟩
          funext t
          change f.toFun (p.toFun t) = f.toFun (p.toFun (r.toFun (s.toFun t)))
          apply congrArg f.toFun
          apply congrArg p.toFun
          apply Subtype.ext
          dsimp only [r, s, Reparam.scale]
          rw [div_one, ← mul_assoc, mul_one_div, div_self p.len_pos.ne', one_mul] }
    let G (X : MooreDSpace) (Y : MultipointedDSpace) (g : MooreDSpaceHom X (denormalize Y)) :
        DSpaceHom (normalize X) Y :=
      { toFun := g.toFun
        continuous_toFun := g.continuous_toFun
        map_states := g.map_states
        map_paths := by
          rintro _ ⟨p, hp, r, rfl⟩
          obtain ⟨q, hq, s, e⟩ := g.map_paths p hp
          have he : @UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top
              (p.toUnit r) g.toFun g.continuous_toFun = q.reparam (r.comp s) := by
            have hext : ∀ a b : @UnitPath Y.Carrier Y.top, a.toFun = b.toFun → a = b := by
              rintro ⟨a, ha⟩ ⟨b, hb⟩ h
              change a = b at h
              subst b
              rfl
            apply hext
            funext t
            exact congrFun e (r.toFun t)
          exact Eq.mpr (congrArg (fun a => a ∈ Y.paths) he) (Y.reparam_closed q hq (r.comp s)) }
    exact ⟨F, G, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro U
    have constCont {X Y : Type} {t : TopologicalSpace X} {v : TopologicalSpace Y}
        {y : Y} : @Continuous X Y t v (fun _ => y) := continuous_const
    let D (T : Type) (S : Set T) : MooreDSpace :=
      { Carrier := T
        top := ⊤
        states := S
        paths := ∅
        endpoints_mem := fun _ h => False.elim h
        reparam_closed := fun _ h => False.elim h
        concat_closed := fun _ h => False.elim h }
    let A := D Unit ∅
    let B := D Bool Set.univ
    let Q := D Unit Set.univ
    let i (b : Bool) : MooreDSpaceHom A B :=
      ⟨fun _ => b, constCont, fun _ _ => trivial, fun _ h => False.elim h⟩
    let q : MooreDSpaceHom B Q :=
      ⟨fun _ => (), constCont, fun _ _ => trivial, fun _ h => False.elim h⟩
    let s : MooreDSpaceHom Q B :=
      ⟨fun _ => false, constCont, fun _ _ => trivial, fun _ h => False.elim h⟩
    have extM {X Y : MooreDSpace} (a b : MooreDSpaceHom X Y)
        (e : ∀ x, a.toFun x = b.toFun x) : a = b := by
      obtain ⟨f, _, _, _⟩ := a
      obtain ⟨g, _, _, _⟩ := b
      have h : f = g := funext e
      subst g
      rfl
    have co : IsCoequalizerMoore (i false) (i true) q := by
      refine ⟨rfl, ?_⟩
      intro Z h e
      have eq : h.toFun false = h.toFun true :=
        congrArg (fun k : MooreDSpaceHom A Z => k.toFun ()) e
      refine ⟨s.comp h, extM _ _ ?_, ?_⟩
      · intro x
        change Bool at x
        cases x
        · rfl
        · exact eq
      · intro u hu
        subst h
        exact extM _ _ (fun _ => rfl)
    let Z : Flow :=
      { States := Bool
        Path := fun _ _ => Unit
        top := fun _ _ => ⊤
        comp := fun _ _ => ()
        continuous_comp := constCont
        comp_assoc := fun _ _ _ => rfl }
    let H : FlowHom (U.obj B) Z :=
      { mapState := fun a => a.val
        mapPath := fun _ => ()
        continuous_mapPath := constCont
        map_comp := fun _ _ => rfl }
    have eqH : (U.map (i false)).comp H = (U.map (i true)).comp H := by
      let mk (f : (U.obj A).States → Bool) : FlowHom (U.obj A) Z :=
        ⟨f, fun _ => (), constCont, fun _ _ => rfl⟩
      exact congrArg mk (show (fun _ : (U.obj A).States => false) = (fun _ => true) from
        funext fun a => False.elim a.property)
    have bad : ∀ u : FlowHom (U.obj Q) Z, (U.map q).comp u = H → False := by
      intro u e
      have e₀ : u.mapState ⟨(), trivial⟩ = false :=
        congrArg (fun k : FlowHom (U.obj B) Z => k.mapState ⟨false, trivial⟩) e
      have e₁ : u.mapState ⟨(), trivial⟩ = true :=
        congrArg (fun k : FlowHom (U.obj B) Z => k.mapState ⟨true, trivial⟩) e
      exact Bool.false_ne_true (e₀.symm.trans e₁)
    constructor
    · refine ⟨A, B, Q, i false, i true, q, co, ?_⟩
      intro hc
      obtain ⟨u, hu, _⟩ := hc.2 H eqH
      exact bad u hu
    · rintro ⟨R, F, G, gf, fg, nat⟩
      have e : (i false).comp (F B Z H) = (i true).comp (F B Z H) := by
        rw [← nat, ← nat, eqH]
      obtain ⟨u, hu, _⟩ := co.2 (F B Z H) e
      apply bad (G Q Z u)
      rw [← gf B Z ((U.map q).comp (G Q Z u)), nat, fg, hu, gf]
  · exact ⟨{ pathTop := fun _ _ _ => ⊤
             continuous_concat := fun _ _ _ _ => continuous_top
             continuous_map := fun _ _ _ => continuous_top }⟩
