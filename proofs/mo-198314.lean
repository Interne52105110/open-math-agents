import OMAStatements.S_mo_198314
import Mathlib

/-!
Every quantity is an integral of a combination α * u + β * v, whose integral is α + β.
For the stationarity, f x * g x y is such a combination in x, because u vanishes on the
right half-line and v on the left one, so g x y only depends on the side of x.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv huv hu1 hv1 hu0 hv0 hp hp1 hq hq1
  have hpq : 0 < p + q := add_pos hp hq
  have hlin : ∀ α β : ℝ, ∫ y, (α * u y + β * v y) = α + β := by
    intro α β
    rw [integral_add (hu.const_mul α) (hv.const_mul β), integral_const_mul, integral_const_mul,
      hu1, hv1]
    ring
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, ?_, fun y => ?_⟩
  · simp only [OMA.S_mo_198314.g]
    split_ifs
    · exact add_nonneg (mul_nonneg (by linarith) (huv y).1) (mul_nonneg hp.le (huv y).2)
    · exact add_nonneg (mul_nonneg hq.le (huv y).1) (mul_nonneg (by linarith) (huv y).2)
  · by_cases hx : x < 0
    · have e : ∀ y, OMA.S_mo_198314.g u v p q x y = (1 - p) * u y + p * v y := fun y => by
        simp only [OMA.S_mo_198314.g, if_pos hx]
      simp only [e]
      rw [hlin]
      ring
    · have e : ∀ y, OMA.S_mo_198314.g u v p q x y = q * u y + (1 - q) * v y := fun y => by
        simp only [OMA.S_mo_198314.g, if_neg hx]
      simp only [e]
      rw [hlin]
      ring
  · simp only [OMA.S_mo_198314.f]
    exact add_nonneg (mul_nonneg (div_nonneg hq.le hpq.le) (huv x).1)
      (mul_nonneg (div_nonneg hp.le hpq.le) (huv x).2)
  · simp only [OMA.S_mo_198314.f]
    rw [hlin]
    linear_combination mul_inv_cancel₀ hpq.ne'
  · have key : ∀ x, OMA.S_mo_198314.f u v p q x * OMA.S_mo_198314.g u v p q x y =
        (q / (p + q) * ((1 - p) * u y + p * v y)) * u x +
          (p / (p + q) * (q * u y + (1 - q) * v y)) * v x := by
      intro x
      simp only [OMA.S_mo_198314.f, OMA.S_mo_198314.g]
      split_ifs with hx
      · rw [hv0 x hx]
        ring
      · rw [hu0 x (not_lt.mp hx)]
        ring
    simp only [key]
    rw [hlin]
    simp only [OMA.S_mo_198314.f]
    ring
