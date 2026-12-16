import OMAStatements.S_mo_435498
import Mathlib

/-!
Both inputs survive the composite. Inertness therefore identifies both
colors with the single color of the intermediate constant tuple.
-/

open OMA.S_mo_435498 in
theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  constructor
  intro F
  have hc (i : Fin 2) : i = F.middle.1 := by
    have e := congrArg (fun f : Operator.Hom mixed (diagonal.obj twoOnes) => f.base i) F.factors
    change (F.left.base i).bind F.right.2 = some i at e
    cases hi : F.left.base i with
    | none => rw [hi] at e; cases e
    | some j => exact F.inert.2 i j hi
  exact zero_ne_one ((hc 0).trans (hc 1).symm)
