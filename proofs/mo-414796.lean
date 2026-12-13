import OMAStatements.S_mo_414796
import Mathlib

/-!
Bracket the log ratio between 177/121 and 256/175.
Monotonicity of the logarithm reduces both comparisons to integer arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  refine ⟨by norm_num, ?_⟩
  let a : ℝ := 23 ^ 5
  let b : ℝ := 2 * 23 * 9 * 109 * 1
  have hb : 0 < Real.log b := Real.log_pos (by norm_num [b])
  have lo := Real.log_lt_log (x := b ^ 177) (y := a ^ 121)
    (by norm_num [b]) (by norm_num [a, b])
  have hi := Real.log_lt_log (x := a ^ 175) (y := b ^ 256)
    (by norm_num [a]) (by norm_num [a, b])
  rw [Real.log_pow b 177, Real.log_pow a 121] at lo
  rw [Real.log_pow a 175, Real.log_pow b 256] at hi
  norm_num [a, b] at lo hi hb ⊢
  constructor
  · apply (lt_div_iff₀ hb).2
    linarith! only [lo, hb]
  · apply (div_lt_iff₀ hb).2
    linarith! only [hi, hb]
