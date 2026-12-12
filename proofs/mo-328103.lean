import OMAStatements.S_mo_328103
import Mathlib

/-!
Apply monotonicity of the logarithm to the product and positive-power norm bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a h
  constructor
  · intro m n hm hn
    rw [← Real.log_mul (norm_ne_zero_iff.mpr (h m hm)) (norm_ne_zero_iff.mpr (h n hn))]
    apply Real.log_le_log (norm_pos_iff.mpr (h _ (by omega)))
    rw [pow_add]
    exact norm_mul_le _ _
  · intro n hn
    rw [← Real.log_pow]
    exact Real.log_le_log (norm_pos_iff.mpr (h n hn)) (norm_pow_le' a hn)
