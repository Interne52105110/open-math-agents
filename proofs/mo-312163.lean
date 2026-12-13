import OMAStatements.S_mo_312163
import Mathlib

/-!
Use trace linearity and the adjoint product rule.
The self-pairing is the trace of a positive semidefinite matrix.
-/

open OMA.S_mo_312163 in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_312163.main := by
  constructor
  · intro n A _ _ π
    unfold tracePairing
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g h
      rw [map_add, add_mul, Matrix.trace_add]
    · intro c f g
      rw [map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    · intro f g h
      rw [map_add, Matrix.conjTranspose_add, mul_add, Matrix.trace_add]
    · intro c f g
      rw [map_smul, Matrix.conjTranspose_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    · intro f g
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · intro f
      have h := Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (π f)).trace_nonneg
      exact ⟨h.1, h.2.symm⟩
  · intro n M
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff
