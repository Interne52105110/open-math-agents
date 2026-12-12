import OMAStatements.S_mo_227849
import Mathlib

/-!
Mathlib's `Order.embedding_from_countable_to_dense` (forth part of back-and-forth).
-/

theorem OMA.solution : type_of% @OMA.S_mo_227849.main := by
  intro α _ _
  exact Order.embedding_from_countable_to_dense α ℚ
