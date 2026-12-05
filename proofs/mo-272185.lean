import OMAStatements.S_mo_272185
import Mathlib

/-!
(Uᴴ Y U)ᴴ (Uᴴ Y U) = Uᴴ Yᴴ (U Uᴴ) Y U = Uᴴ (Yᴴ Y) U, and by cyclicity of the trace
trace (Uᴴ M U) = trace (U Uᴴ M) = trace M.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have e : Uᴴ * (Yᴴ * U) * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y) * U := by
    rw [show Uᴴ * (Yᴴ * U) * (Uᴴ * Y * U) = Uᴴ * Yᴴ * (U * Uᴴ) * Y * U by
      simp only [Matrix.mul_assoc], h, Matrix.mul_one, Matrix.mul_assoc Uᴴ Yᴴ Y]
  rw [e, Matrix.trace_mul_cycle, h, Matrix.one_mul]
