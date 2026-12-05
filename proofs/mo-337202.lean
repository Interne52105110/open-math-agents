import OMAStatements.S_mo_337202
import Mathlib

/-!
Squaring c d = a b and using c² = 1 + a², d² = 1 + b² gives (1 + a²)(1 + b²) = a² b², that is
1 + a² + b² = 0, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have h : 1 + a ^ 2 + b ^ 2 = 0 := by
    linear_combination (-d ^ 2) * h1 - (1 + a ^ 2) * h2 + (c * d + a * b) * h3
  nlinarith [sq_nonneg a, sq_nonneg b]
