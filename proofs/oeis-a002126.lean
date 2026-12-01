import OMAStatements.S_oeis_a002126

/-!
The condition is an explicit formula for `a n`, so it defines exactly one sequence.
-/

open OMA.S_oeis_a002126

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main := by
  refine ⟨fun n => ((Finset.range (n + 1)).filter fun p =>
    (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card, fun n => rfl, fun b hb => ?_⟩
  funext n
  exact hb n
