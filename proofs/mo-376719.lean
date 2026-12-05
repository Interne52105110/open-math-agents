import OMAStatements.S_mo_376719
import Mathlib

/-!
Direct computation with 2x2 matrices: `[E,F] = H`, and `eta` reads `(A 0 0 - A 1 1)/2`,
which gives `0, 0, 1` on `E, F, H`, `1` on `[E,F]`, and `0` on `[H,E] = 2E` and `[H,F] = -2F`.
-/

open OMA.S_mo_376719 in
theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : bracket E F = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bracket, E, F, H]
  refine ⟨hEF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eta, E]
  · simp [eta, F]
  · norm_num [eta, H]
  · rw [hEF]
    norm_num [eta, H]
  · simp [eta, bracket, H, E]
  · simp [eta, bracket, H, F]
