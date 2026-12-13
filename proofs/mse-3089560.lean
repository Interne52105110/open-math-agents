import OMAStatements.S_mse_3089560
import Mathlib

/-!
Separate even and odd indices. The lower labels occur at twice their
value and the upper labels at twice their distance from n plus one.
The two parities give opposite signs for the edge differences.
-/

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  unfold OMA.S_mse_3089560.label
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    split <;> omega
  · intro i j hi hj h
    split at h <;> split at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      split <;> omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      split <;> omega
  · intro i hi
    split <;> split <;> omega
