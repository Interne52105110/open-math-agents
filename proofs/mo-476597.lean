import OMAStatements.S_mo_476597
import Mathlib

/-!
Increment each diagonal entry. Each output coordinate uses only two projections.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r i => r i i + 1, ?_, ?_⟩
  · fun_prop
  · intro r i h
    exact Nat.succ_ne_self _ (congrFun h i)
