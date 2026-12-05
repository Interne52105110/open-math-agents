import OMAStatements.S_mo_237860
import Mathlib

/-!
Direct 2 × 2 computation: both products have diagonal entries `a * a⁻¹ = 1` and
off-diagonal entries `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  have e : ∀ b, OMA.S_mo_237860.skew b = !![0, b; -b, 0] := fun b => by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e, e, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp [ha]
