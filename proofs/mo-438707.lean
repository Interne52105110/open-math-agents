import OMAStatements.S_mo_438707
import Mathlib

/-!
Trace linearity and cyclicity give the first three identities. For a
Hermitian matrix the square is its Gram matrix, with nonnegative real trace.
-/

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_438707.main := by
  intro N A B C c
  refine ⟨congrArg Complex.re (Matrix.trace_mul_comm A B), ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_mul, Matrix.trace_add, Complex.add_re]
  · rw [smul_mul_assoc, Matrix.trace_smul]
    simp
  · intro h
    have hp := Matrix.posSemidef_conjTranspose_mul_self A
    have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)
    rw [h.eq] at hp hz
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
    refine ⟨hr, ?_⟩
    rw [← hz]
    exact ⟨fun e => Complex.ext e hi.symm, fun e => by rw [e, Complex.zero_re]⟩
  · exact fun ha hb => ha.add hb
  · exact fun ha hc => ha.smul (show 0 ≤ (c : ℂ) by exact Complex.nonneg_iff.mpr ⟨hc, rfl⟩)
