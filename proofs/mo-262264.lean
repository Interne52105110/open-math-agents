import OMAStatements.S_mo_262264
import Mathlib

/-!
Triangle inequality: the norm of the sum is at most the sum of the norms, and each
term exp(φ x * I) has norm one since φ x is real. The sum of ones is the cardinality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine (norm_sum_le _ _).trans ?_
  simp
