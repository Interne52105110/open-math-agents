import OMAStatements.S_mo_262642
import Mathlib

/-!
Equal objects have equal identity arrows; conversely the domain map recovers an object from its
identity arrow.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262642.main := by
  intro Obj Arr dom _ identity hdom _ A B
  constructor
  · intro h
    rw [h]
  · intro h
    have h1 := congrArg dom h
    rw [hdom A, hdom B] at h1
    exact h1
