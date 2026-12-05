import OMAStatements.S_mo_401288
import Mathlib

/-!
Entrywise computation with explicit 2x2 matrices. For a traceless A we have
A 1 1 = -A 0 0, and then A = A01 E + A10 F + A00 H entry by entry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_401288.E OMA.S_mo_401288.F OMA.S_mo_401288.H
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · unfold OMA.S_mo_401288.E OMA.S_mo_401288.H
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · unfold OMA.S_mo_401288.F OMA.S_mo_401288.H
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro A h
    rw [Matrix.trace_fin_two] at h
    have ht : A 1 1 = -A 0 0 := by linear_combination h
    conv_lhs => rw [Matrix.eta_fin_two A]
    rw [ht]
    unfold OMA.S_mo_401288.E OMA.S_mo_401288.F OMA.S_mo_401288.H
    ext i j
    fin_cases i <;> fin_cases j <;> simp
