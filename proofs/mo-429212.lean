import OMAStatements.S_mo_429212
import Mathlib

/-!
Recover the initial base coordinate by evaluating the path at zero. Lift each path with constant fiber coordinate.
-/

open unitInterval OMA.S_mo_429212 in
theorem OMA.solution : type_of% @OMA.S_mo_429212.main := by
  intro B F _ _
  let p : C(B × F, B) := ContinuousMap.fst
  have ev : Continuous (fun x : Cocyl p => x.val.1) :=
    continuous_subtype_val.fst
  have fib : Continuous (fun x : Cocyl p => x.val.2.2) :=
    continuous_subtype_val.snd.snd
  constructor
  · exact ⟨{
      toFun := fun x => (x.val.1, x.val.2.2)
      invFun := fun y => ⟨(y.1, y.1 0, y.2), rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact Prod.ext rfl (Prod.ext x.property rfl)
      right_inv := fun _ => rfl
      continuous_toFun := ev.prodMk fib
      continuous_invFun := by
        apply Continuous.subtype_mk
        fun_prop }⟩
  · let L : C(Cocyl p × I, B × F) :=
      ⟨fun y => (y.1.val.1 y.2, y.1.val.2.2),
        (continuous_eval.comp ((ev.comp continuous_fst).prodMk continuous_snd)).prodMk (fib.comp continuous_fst)⟩
    exact ⟨L.curry, ⟨fun _ _ => rfl, fun x => Prod.ext x.property rfl⟩,
      fun _ _ _ _ => rfl⟩