import OMAStatements.S_mo_413726
import Mathlib

/-!
For the pair of frame indices `(0, 2)` a direct evaluation of the formulas gives
`sectional r 0 2 = r ^ 2 / 4` for `r > 0`, which is unbounded: taking
`r = 2 (|C| + 1)` beats any proposed bound `C`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413726.main := by
  rintro ⟨C, hC⟩
  have key : ∀ r : ℝ, 0 < r → OMA.S_mo_413726.sectional r 0 2 = r ^ 2 / 4 := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    simp [OMA.S_mo_413726.sectional, OMA.S_mo_413726.Gamma, OMA.S_mo_413726.D,
      OMA.S_mo_413726.metric, OMA.S_mo_413726.weight, OMA.S_mo_413726.bracket,
      Fin.sum_univ_four]
    field_simp
    ring
  have h := hC (2 * (|C| + 1)) (by positivity) 0 2 (by decide)
  rw [key _ (by positivity)] at h
  nlinarith [abs_nonneg C, le_abs_self C]
