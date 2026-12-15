import OMAStatements.S_mo_362269
import Mathlib

/-!
The cylinder projection induces a surjection, so its two left inverses agree.
Pass this equality through the generated relation and apply it to both composites.
-/

open OMA.S_mo_362269 in
theorem OMA.solution : type_of% @OMA.S_mo_362269.main := by
  have ends : (∀ (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat) (X : S.Obj),
      E.map i (S.i0 X) = E.map i (S.i1 X)) := by
    intro S G E i X
    obtain ⟨e, he⟩ := E.proj_iso i X
    have h := congrArg (fun f => E.map i f) ((S.proj_i0 X).trans (S.proj_i1 X).symm)
    rw [E.map_comp, E.map_comp, ← he] at h
    have extH : ∀ f g : GaloisHom (E.H i (S.cyl X)) (E.H i X),
        f.toFun = g.toFun → f = g := by
      rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
      cases (show f = g from hfg)
      rfl
    apply extH
    funext w
    have hw := congrArg (fun f => f.toFun (e.invHom.toFun w)) h
    simpa only [GaloisHom.comp, e.right_inv] using hw
  have step : (∀ (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat) {X Y : S.Obj}
      (f g : S.Hom X Y), A1Homotopic S f g → E.map i f = E.map i g) := by
    rintro S G E i X Y _ _ ⟨H, rfl, rfl⟩
    rw [E.map_comp, E.map_comp, ends S G E i X]
  have rel : (∀ (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat) {X Y : S.Obj}
      (f g : S.Hom X Y), A1HomotopyRel S f g → E.map i f = E.map i g) := by
    intro S G E i X Y f g h
    induction h with
    | refl => rfl
    | step h => exact step S G E i _ _ h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ik => exact ih.trans ik
  refine ⟨ends, step, rel, ?_⟩
  intro S G E i X Y e
  refine ⟨⟨E.map i e.toMor, E.map i e.invMor, ?_, ?_⟩, rfl, rfl⟩
  · have h := rel S G E i _ _ e.right_hom
    rw [E.map_comp, E.map_id] at h
    exact fun v => congrArg (fun f => f.toFun v) h
  · have h := rel S G E i _ _ e.left_hom
    rw [E.map_comp, E.map_id] at h
    exact fun v => congrArg (fun f => f.toFun v) h
