import OMAStatements.S_mo_195532
import Mathlib

/-! The statement quantifies over every linear map; the zero map sends `1 ⊗ 1` to `0`, not to `1`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532.main) := by
  intro h
  have h1 := h 0 1
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1
