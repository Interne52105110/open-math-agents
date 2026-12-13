import OMAStatements.S_mo_501090
import Mathlib

/-!
Take a sphere over another torus point and retract by projection.
A path in the torus moves this sphere to the original one.
-/

open OMA.S_mo_501090 in
theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  let a : Torus2 := (-1, 1)
  have ha : a ≠ (1, 1) := by
    intro h
    have e : (-1 : ℂ) = 1 := congrArg (fun b : Torus2 => (b.1 : ℂ)) h
    norm_num at e
  let i : C(Sphere2, Complement) :=
    ⟨fun x => ⟨(a, x), ha⟩, by fun_prop⟩
  let r : C(Complement, Sphere2) :=
    ⟨fun x => x.val.2, continuous_subtype_val.snd⟩
  let p := PathConnectedSpace.somePath a ((1, 1) : Torus2)
  refine ⟨i, r, rfl, ?_, ?_, ?_⟩
  · exact ⟨{
      toFun := fun t => (p t.1, t.2)
      continuous_toFun := (p.continuous.comp continuous_fst).prodMk continuous_snd
      map_zero_left := fun x => congrArg (fun b => (b, x)) p.source
      map_one_left := fun x => congrArg (fun b => (b, x)) p.target
    }⟩
  · intro Y _ g h H
    exact (ContinuousMap.Homotopic.refl r).comp H
  · intro x H
    exact (ContinuousMap.Homotopic.refl r).comp H
