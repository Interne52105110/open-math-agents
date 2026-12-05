import OMAStatements.S_mse_4932367
import Mathlib

/-!
One step of the extended machine on a lifted configuration is the lift of one step of the
original machine (the new state is never entered). Induction on t gives the equality of runs,
and the lift maps a state to none exactly when the state is none.
-/

open OMA.S_mse_4932367 in
theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have key : ∀ d : Configuration n, step (extend M) (lift d) = lift (step M d) := by
    rintro ⟨tape, head, state⟩
    cases state with
    | none => rfl
    | some q =>
      rcases hM : M q (tape head) with ⟨color, right, s⟩
      simp [step, lift, extend, hM]
  have hrun : ∀ t, run (extend M) (lift c) t = lift (run M c t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show step (extend M) (run (extend M) (lift c) t) = lift (step M (run M c t))
      rw [ih, key]
  refine ⟨hrun t, ?_⟩
  rw [hrun t]
  simp [lift]
