import OMAStatements.S_mo_451607
import Mathlib

/-!
Take `b y = 2 * √(min |y| 1)`, continuous with values in `[0, 2]`. The functions `y₁ = 0` and
`y₂ t = t ^ 2` both start at `0` and solve `y' = b y` on `[0, 1]`: `b 0 = 0`, and for
`t ∈ [0, 1]` we have `b (t ^ 2) = 2 * √(t ^ 2) = 2 * t`. They differ at `t = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451607.main := by
  refine ⟨fun y => 2 * Real.sqrt (min |y| 1), ?_, ?_, fun _ => 0, fun t => t ^ 2, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.min continuous_const))
  · intro y
    have h1 : Real.sqrt (min |y| 1) ≤ 1 :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq Real.sqrt_one
    have h0 : 0 ≤ Real.sqrt (min |y| 1) := Real.sqrt_nonneg _
    constructor
    · show 0 ≤ 2 * Real.sqrt (min |y| 1)
      linarith
    · show 2 * Real.sqrt (min |y| 1) ≤ 2
      linarith
  · show (0 : ℝ) = (0 : ℝ) ^ 2
    norm_num
  · show (0 : ℝ) ≠ (1 : ℝ) ^ 2
    norm_num
  · intro t _
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * Real.sqrt (min |(0 : ℝ)| 1)) t
    rw [abs_zero, min_eq_left zero_le_one, Real.sqrt_zero, mul_zero]
    exact hasDerivAt_const t 0
  · intro t ht
    show HasDerivAt (fun t : ℝ => t ^ 2) (2 * Real.sqrt (min |t ^ 2| 1)) t
    have hle : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    rw [abs_of_nonneg (sq_nonneg t), min_eq_left hle, Real.sqrt_sq ht.1]
    simpa using hasDerivAt_pow 2 t
