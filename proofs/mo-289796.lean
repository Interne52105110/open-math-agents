import OMAStatements.S_mo_289796
import Mathlib

/-!
Integrate the squared deviation from the mean. Vanishing is equivalent to almost everywhere equality, and the area relation reduces the final condition to an absolute value.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_289796.main := by
  intro M _ μ _ f e K hm _ hf hf2 he A c
  have ha : 0 < A := ENNReal.toReal_pos hm (measure_ne_top μ _)
  let g := fun x => f x ^ 2 - (2*c) * f x + c ^ 2
  have hg (x) : g x = (f x - c)^2 := by unfold g; ring
  have hi : Integrable g μ := (hf2.sub (hf.const_mul (2*c))).add (integrable_const _)
  have hn : 0 ≤ g := fun x => by change 0 ≤ g x; rw [hg]; positivity
  have hv : (∫ x, g x ∂μ) = (∫ x, f x ^ 2 ∂μ) - (2 * Real.pi * (e : ℝ)) ^ 2 / A := by
    unfold g
    have hsub : Integrable (fun x => f x ^ 2 - 2*c*f x) μ := hf2.sub (hf.const_mul (2*c))
    rw [integral_add hsub (integrable_const (c^2)),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, he, integral_const, smul_eq_mul]
    change _ - _ + A * c ^ 2 = _
    unfold c
    field_simp
    ring
  refine ⟨sub_nonneg.mp (hv ▸ integral_nonneg hn : 0 ≤ (∫ x, f x ^ 2 ∂μ) -
    (2 * Real.pi * (e : ℝ)) ^ 2 / A), ?_, ?_⟩
  · rw [← sub_eq_zero, ← hv, integral_eq_zero_iff_of_nonneg hn hi]
    constructor
    · intro h
      filter_upwards [h] with x hx
      change g x = 0 at hx
      rw [hg, sq_eq_zero_iff, sub_eq_zero] at hx
      exact hx
    · intro h
      filter_upwards [h] with x hx
      change g x = 0
      rw [hg, hx, sub_self, zero_pow (by decide : 2 ≠ 0)]
  · intro hk
    unfold c
    rw [abs_div, abs_of_pos ha, div_eq_iff ha.ne', hk, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have heq : 2 * Real.pi * |(e : ℝ)| = 4 * Real.pi ↔ |(e : ℝ)| = 2 := by
      rw [show 4 * Real.pi = 2 * Real.pi * 2 by ring]
      exact mul_right_inj' (by positivity)
    rw [heq, abs_eq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_cast
