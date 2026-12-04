import OMAStatements.S_mo_284972
import Mathlib

/-! The constant polynomial `1` has exact degree `0` but not exact degree `1`, although `0 ≤ 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_284972.main := by
  intro h
  have h1 : (1 : Polynomial ℂ) ∈ OMA.S_mo_284972.exactDegree 0 := by
    show (1 : Polynomial ℂ) ≠ 0 ∧ (((1 : Polynomial ℂ).natDegree : ℕ) : ℤ) = 0
    simp
  have h2 : (1 : Polynomial ℂ) ∈ OMA.S_mo_284972.exactDegree 1 :=
    h (by norm_num : (0 : ℤ) ≤ 1) h1
  have h3 : (((1 : Polynomial ℂ).natDegree : ℕ) : ℤ) = 1 := h2.2
  simp at h3
