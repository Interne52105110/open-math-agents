import OMAStatements.S_mo_486070
import Mathlib

/-!
Apply the index annihilation identity to the rational divided by the index.
-/

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H h
  apply top_unique
  intro x _
  have hx := H.nsmul_index_mem (x / H.index)
  rwa [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)] at hx
