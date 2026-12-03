import OMAStatements.S_mo_425232
import Mathlib

/-!
For `r > 0` the derivative of `t ↦ c₁ t ^ (2 - n - α) + c₂` at `r` is
`c₁ (2 - n - α) r ^ (2 - n - α - 1)`, and `r ^ (n - 1 + α) * r ^ (2 - n - α - 1) = r ^ 0 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have h1 : HasDerivAt (fun t : ℝ => c₁ * t ^ (2 - n - α) + c₂)
      (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1))) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c₁).add_const c₂
  rw [h1.deriv]
  have h2 : r ^ (n - 1 + α) * r ^ (2 - n - α - 1) = 1 := by
    rw [← Real.rpow_add hr]
    have h3 : n - 1 + α + (2 - n - α - 1) = 0 := by ring
    rw [h3, Real.rpow_zero]
  calc r ^ (n - 1 + α) * (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1)))
      = c₁ * (2 - n - α) * (r ^ (n - 1 + α) * r ^ (2 - n - α - 1)) := by ring
    _ = c₁ * (2 - n - α) := by rw [h2, mul_one]
