import OMAStatements.S_oeis_a007508

/-!
The condition is an explicit formula for `a n`, so it defines exactly one sequence.
-/

open OMA.S_oeis_a007508

theorem OMA.solution : type_of% @OMA.S_oeis_a007508.main := by
  refine ⟨fun n => TwinPrimePairsBelow n.1, fun n => rfl, fun b hb => ?_⟩
  funext n
  exact hb n
