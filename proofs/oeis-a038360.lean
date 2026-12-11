import OMAStatements.S_oeis_a038360
import Mathlib

/-!
The sequence `b` is defined as `a` itself, so the claimed equality holds by reflexivity.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a038360.main := by
  intro n _ _
  rfl
