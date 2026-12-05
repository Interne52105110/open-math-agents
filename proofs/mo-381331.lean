import OMAStatements.S_mo_381331
import Mathlib

/-!
Pick r0 in [pi/2, pi] with sin r0 + r0 cos r0 = 0 (intermediate value theorem). On the circle of
radius r0 in the plane z = 0 the field is a constant multiple of the rotation field, so a uniform
rotation of angular speed sin r0 / (r0 + sin r0 cos r0) is a nonconstant periodic integral curve.
-/

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  have hcont : ContinuousOn (fun r : ℝ => Real.sin r + r * Real.cos r) (Set.Icc (π / 2) π) :=
    (Real.continuous_sin.add (continuous_id.mul Real.continuous_cos)).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (Real.sin π + π * Real.cos π)
      (Real.sin (π / 2) + π / 2 * Real.cos (π / 2)) := by
    rw [Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨r0, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont h0
  have hr : Real.sin r0 + r0 * Real.cos r0 = 0 := hr0
  have hrgt : 1 < r0 := by linarith [Real.pi_gt_three]
  have hr0pos : 0 < r0 := by linarith
  have hSC := Real.sin_sq_add_cos_sq r0
  have hS0 : 0 ≤ Real.sin r0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hr2
  have hS : 0 < Real.sin r0 := by
    rcases hS0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hm : r0 * Real.cos r0 = 0 := by
        rw [← h] at hr
        linarith
      have hC : Real.cos r0 = 0 := by
        rcases mul_eq_zero.mp hm with h' | h'
        · linarith
        · exact h'
      rw [← h, hC] at hSC
      norm_num at hSC
  have hD : 0 < r0 + Real.sin r0 * Real.cos r0 := by
    have h1 : r0 * (r0 + Real.sin r0 * Real.cos r0) = r0 ^ 2 - Real.sin r0 ^ 2 := by
      linear_combination Real.sin r0 * hr
    have h2 : Real.sin r0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos r0)]
    have h3 : 0 < r0 * (r0 + Real.sin r0 * Real.cos r0) := by
      rw [h1]
      nlinarith
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = Real.sin r0 / (r0 + Real.sin r0 * Real.cos r0) := ⟨_, rfl⟩
  have hωpos : 0 < ω := by
    rw [hω]
    exact div_pos hS hD
  refine ⟨fun t => (r0 * Real.cos (ω * t), r0 * Real.sin (ω * t), 0), 2 * π / ω,
    div_pos (by linarith [Real.pi_pos]) hωpos, ?_, ?_, ?_⟩
  · intro t
    have hsq : Real.sqrt ((r0 * Real.cos (ω * t)) ^ 2 + (r0 * Real.sin (ω * t)) ^ 2) = r0 := by
      rw [show (r0 * Real.cos (ω * t)) ^ 2 + (r0 * Real.sin (ω * t)) ^ 2 = r0 ^ 2 by
        linear_combination r0 ^ 2 * Real.cos_sq_add_sin_sq (ω * t)]
      exact Real.sqrt_sq hr0pos.le
    have hR : OMA.S_mo_381331.R (r0 * Real.cos (ω * t), r0 * Real.sin (ω * t), 0) =
        (-(r0 * Real.sin (ω * t) * Real.sin r0) / (r0 + Real.sin r0 * Real.cos r0),
          (r0 * Real.cos (ω * t) * Real.sin r0) / (r0 + Real.sin r0 * Real.cos r0), 0) := by
      unfold OMA.S_mo_381331.R
      dsimp only
      rw [hsq, if_neg hr0pos.ne', hr, zero_div]
    show HasDerivAt _ (OMA.S_mo_381331.R (r0 * Real.cos (ω * t), r0 * Real.sin (ω * t), 0)) t
    rw [hR]
    have h1 : HasDerivAt (fun s => r0 * Real.cos (ω * s))
        (r0 * (-Real.sin (ω * t) * (ω * 1))) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul r0
    have h2 : HasDerivAt (fun s => r0 * Real.sin (ω * s))
        (r0 * (Real.cos (ω * t) * (ω * 1))) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul r0
    have h3 := h1.prodMk (h2.prodMk (hasDerivAt_const t (0 : ℝ)))
    convert h3 using 1
    rw [Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, rfl⟩
    · rw [hω]
      ring
    · rw [hω]
      ring
  · intro t
    have hper : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
      linear_combination (2 * π) * mul_inv_cancel₀ hωpos.ne'
    simp only [hper, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨π / ω, fun h => ?_⟩
    have h' : r0 * Real.cos (ω * (π / ω)) = r0 * Real.cos (ω * 0) := congrArg Prod.fst h
    have hpi : ω * (π / ω) = π := by
      linear_combination π * mul_inv_cancel₀ hωpos.ne'
    rw [hpi, mul_zero, Real.cos_pi, Real.cos_zero] at h'
    linarith
