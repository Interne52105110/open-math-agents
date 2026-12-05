import OMAStatements.S_mo_429995
import Mathlib

/-!
By cyclicity of the trace, tr (P * A^k * Q) = tr (Q * (P * A^k)) = tr ((Q * P) * A^k) = tr (A^k),
using only Q * P = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q h k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
