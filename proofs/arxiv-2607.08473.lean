import OMAStatements.S_arxiv_2607_08473
import Mathlib

/-!
Multiplying the second and third edge equations by their denominators gives polynomial identities
(checked by `linear_combination` from the facts `t * t⁻¹ = 1`): the third equation says
`(x - 1) * (z - 1) = 1 - y`, and, given `x * y ^ 2 * z = 1`, the second says `(1 - x) * (1 - z) = 1 - y`;
both are the relation `x * z - x + y - z = 0`. For the Jacobian, `b = -2 a x z`; if `a ≠ 0` then
`y = 2 x (z - 1) = 2 z (x - 1)`, so `x = z = 4 / 3`, `y = 8 / 9`, contradicting `x * y ^ 2 * z = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have h1x : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h1y : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hX : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hY : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have hZ : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hw : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y
  have hu : (1 - x) ^ 2 * ((1 - x) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 h1x)
  have hv : (1 - z) ^ 2 * ((1 - z) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 h1z)
  have hP : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) *
      (x * y ^ 2 * z * ((1 - x) * (1 - z))) = 1 - y := by
    linear_combination (1 - y) * (
      ((1 - z) ^ 2 * ((1 - z) ^ 2)⁻¹) * (x * x⁻¹) * (y * y⁻¹) ^ 2 * (z * z⁻¹) *
        ((1 - y) * (1 - y)⁻¹) * hu
      + (x * x⁻¹) * (y * y⁻¹) ^ 2 * (z * z⁻¹) * ((1 - y) * (1 - y)⁻¹) * hv
      + (y * y⁻¹) ^ 2 * (z * z⁻¹) * ((1 - y) * (1 - y)⁻¹) * hX
      + (y * y⁻¹ + 1) * (z * z⁻¹) * ((1 - y) * (1 - y)⁻¹) * hY
      + ((1 - y) * (1 - y)⁻¹) * hZ + hw)
  have hQ : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) * (1 - y)
      = (x - 1) * (z - 1) := by
    linear_combination (x - 1) * (z - 1) * ((z * z⁻¹) * ((1 - y) * (1 - y)⁻¹) * hX
      + ((1 - y) * (1 - y)⁻¹) * hZ + hw)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold OMA.S_arxiv_2607_08473.m007EdgeEquations at h
    obtain ⟨h1, -, h3⟩ := h
    exact ⟨h1, by linear_combination (1 - y) * h3 - hQ⟩
  · obtain ⟨h1, hrel⟩ := h
    unfold OMA.S_arxiv_2607_08473.m007EdgeEquations
    refine ⟨h1, ?_, ?_⟩
    · set L := (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
        ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z)
      have e : L * (1 - y) = 1 * (1 - y) := by
        linear_combination hP - L * ((1 - x) * (1 - z)) * h1 - L * hrel
      exact mul_right_cancel₀ h1y e
    · set E := x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z)
      have e : E * (1 - y) = 1 * (1 - y) := by
        linear_combination hQ + hrel
      exact mul_right_cancel₀ h1y e
  · intro h1 hrel a b e1 e2 e3
    have ha : a = 0 := by
      by_contra ha
      have g1 : a * (y * z - 2 * x * z * (z - 1)) = 0 := by
        linear_combination e1 - (z - 1) * e2
      have g2 : a * (x * y - 2 * x * z * (x - 1)) = 0 := by
        linear_combination e3 - (x - 1) * e2
      have k1 := (mul_eq_zero.mp g1).resolve_left ha
      have k2 := (mul_eq_zero.mp g2).resolve_left ha
      have f1 : y = 2 * x * (z - 1) :=
        mul_right_cancel₀ hz (by linear_combination k1)
      have f2 : y = 2 * z * (x - 1) :=
        mul_left_cancel₀ hx (by linear_combination k2)
      have hxz : x = z := by linear_combination (f1 - f2) / 2
      subst hxz
      have h3 : x * (3 * x - 4) = 0 := by linear_combination hrel - f1
      have h4 := (mul_eq_zero.mp h3).resolve_left hx
      have hx43 : x = 4 / 3 := by linear_combination h4 / 3
      have hy89 : y = 8 / 9 := by rw [f1, hx43]; norm_num
      rw [hx43, hy89] at h1
      norm_num at h1
    exact ⟨ha, by linear_combination e2 - 2 * x * z * ha⟩
