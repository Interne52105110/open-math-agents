import OMAStatements.S_mo_243087
import Mathlib

/-!
Use cyclicity for symmetry and conjugation invariance. On skew-Hermitian matrices the quadratic form is the trace of the Gram matrix.
-/

open OMA.S_mo_243087 Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_243087.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A A' C r
    simp [B, add_mul, add_comm, Complex.mul_re]
  · intro A C
    unfold B
    rw [trace_mul_comm]
  · intro A ha
    have e : B A A = (Aᴴ * A).trace.re := by
      rw [ha.1, neg_mul, trace_neg]
      rfl
    rw [e]
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg
    refine ⟨hr, ?_⟩
    constructor
    · intro h
      exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext h hi.symm)
    · rintro rfl
      simp
  · intro U hu A C
    have h : Uᴴ * U = 1 := hu.1
    unfold B
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * A) Uᴴ, h, mul_one,
      trace_mul_cycle, ← mul_assoc Uᴴ, h, one_mul]