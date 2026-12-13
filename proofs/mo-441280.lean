import OMAStatements.S_mo_441280
import Mathlib

/-!
Use the first isomorphism theorem for modules.
The Boolean map identifies one and two and detects zero by cases.
-/

open OMA.S_mo_441280 in
theorem OMA.solution : type_of% @OMA.S_mo_441280.main := by
  constructor
  · intro R M N _ _ _ _ _ f
    exact ⟨Submodule.ker_mkQ _, fun h => ⟨f.quotKerEquivOfSurjective h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_ | _⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro n
    cases n with
    | zero => exact iff_of_true rfl rfl
    | succ n =>
      exact iff_of_false (fun h => Bool.noConfusion (congrArg BooleanSemifield.val h))
        (Nat.succ_ne_zero n)
  · intro h
    exact absurd (h (show natToBool 1 = natToBool 2 from rfl)) (by decide)
