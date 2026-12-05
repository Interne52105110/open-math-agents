import OMAStatements.S_mo_188358
import Mathlib

/-!
Suppose `f x ≠ g x` and put `d = f x - g x`. The continuous function `d * (f - g)` exceeds `d * d / 2`
on a ball around `x`. Some fiber of positive finite measure lies in that ball, so the integral of
`d * (f - g)` over it is positive; but it is `d * (∫ f - ∫ g) = 0` by hypothesis.
-/

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_188358.main := by
  intro n _ F hF hcov f g hf hg hfi hgi hint
  funext x
  by_contra hne
  obtain ⟨d, hd_def⟩ : ∃ d, d = f x - g x := ⟨_, rfl⟩
  have hd : d ≠ 0 := by
    rw [hd_def]
    exact sub_ne_zero.mpr hne
  have hd2 : 0 < d * d := mul_self_pos.mpr hd
  have hopen : IsOpen {y | d * d / 2 < d * (f y - g y)} :=
    isOpen_lt continuous_const (continuous_const.mul (hf.sub hg))
  have hx : x ∈ {y | d * d / 2 < d * (f y - g y)} := by
    show d * d / 2 < d * (f x - g x)
    rw [← hd_def]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  obtain ⟨t, z, ht, hsub, hpos, hfin⟩ := hcov x ε hε
  have hmeas : MeasurableSet (F t ⁻¹' {z}) :=
    (isClosed_singleton.preimage (hF t ht)).measurableSet
  have hint0 : ∫ y in F t ⁻¹' {z}, d * (f y - g y) ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) = 0 := by
    rw [integral_const_mul, integral_sub (hfi t z ht) (hgi t z ht), hint t z ht, sub_self,
      mul_zero]
  have hge := setIntegral_ge_of_const_le (c := d * d / 2) (f := fun y => d * (f y - g y)) hmeas
    hfin.ne (fun y hy => le_of_lt (show d * d / 2 < d * (f y - g y) from hball (hsub hy)))
    (((hfi t z ht).sub (hgi t z ht)).const_mul d)
  rw [hint0, smul_eq_mul] at hge
  have hpos' : 0 < (Measure.hausdorffMeasure ((n : ℝ) - 1)).real (F t ⁻¹' {z}) :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have := mul_pos hpos' (half_pos hd2)
  linarith
