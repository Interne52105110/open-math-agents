import OMAStatements.S_mo_198037
import Mathlib

/-!
The fork condition would identify the two distinct constant objects at every object
of the cone point. Thus its category is empty and the lift is unique.
-/

open OMA.S_mo_198037 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_198037.main := by
  refine ⟨Fork.IsLimit.mk' _ ?_⟩
  intro s
  have absurdObj (x : s.pt) : False := by
    have h := congrArg (fun F : s.pt ⟶ TwoCat => F.toFunctor.obj x) s.condition
    change IndiscreteBool.f = IndiscreteBool.t at h
    cases h
  let l : s.pt ⟶ EmptyCat :=
    { toFunctor :=
        { obj := fun x => (absurdObj x).elim
          map := fun {x _} _ => (absurdObj x).elim
          map_id := fun x => (absurdObj x).elim
          map_comp := fun {x _ _} _ _ => (absurdObj x).elim } }
  refine ⟨l, ?_, ?_⟩
  · apply Cat.ext
    apply CategoryTheory.Functor.ext
    · intro x; exact (absurdObj x).elim
    · intro x; exact (absurdObj x).elim
  · intro m _
    apply Cat.ext
    apply CategoryTheory.Functor.ext
    · intro x; exact (absurdObj x).elim
    · intro x; exact (absurdObj x).elim
