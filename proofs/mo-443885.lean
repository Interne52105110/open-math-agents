import OMAStatements.S_mo_443885
import Mathlib

/-!
Scale the integration variable by the positive eigenvalue.
For the norm estimate, bound the power of the eigenvalue by the
same power of one plus the eigenvalue.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_443885.main := by
  constructor
  · intro a l ha _ hl
    rcases hl.eq_or_lt with h | h
    · subst l
      simp [Real.zero_rpow ha.ne']
    let g : ℝ → ℝ := fun t => t ^ (-a - 1) * (Real.exp (-t) - 1)
    have hs := integral_comp_mul_right_Ioi' g 0 h
    rw [zero_mul, smul_eq_mul] at hs
    change _ = l ^ a * ∫ t in Set.Ioi (0 : ℝ), g t
    rw [← hs, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp [g]
    rw [Real.mul_rpow ht'.le h.le, neg_mul]
    have he : l ^ a * l * l ^ (-a - 1) = 1 := by
      rw [← Real.rpow_add_one h.ne', ← Real.rpow_add h]
      rw [show a + 1 + (-a - 1) = 0 by ring, Real.rpow_zero]
    linear_combination -(t ^ (-a - 1) * (Real.exp (-(t * l)) - 1)) * he
  · intro Ω _ μ a s l u ha _ hl hi hj
    apply integral_mono hi hj
    intro w
    have hw := hl w
    have hp : 0 < 1 + l w := by linarith
    dsimp
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ (1 + l w) ^ (s - 2 * a) * ((1 + l w) ^ a) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow hw (by linarith) ha.le) 2) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
        rw [show s - 2 * a + a * ((2 : ℕ) : ℝ) = s by push_cast; ring]
