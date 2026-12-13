import OMAStatements.S_mo_245013
import Mathlib

/-!
The upper boundary belongs to the strip. Translating horizontally by one
in each direction realizes every point as a midpoint.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun _ hp => hp.2, ⟨(0, 1), ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ hp
  refine ⟨(x - 1, y), (x + 1, y), hp, hp, ?_, ?_, ?_⟩
  · intro h
    have e : x - 1 = x + 1 := congrArg Prod.fst h
    linarith
  · change x = (x - 1 + (x + 1)) / 2
    ring
  · change y = (y + y) / 2
    ring
