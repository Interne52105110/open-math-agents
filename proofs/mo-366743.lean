import OMAStatements.S_mo_366743
import Mathlib

/-!
Part 1: pointwise, d(f,g) min(p,q) is at most p d(Ty,f) + q d(Ty,g) by the triangle
inequality; integrating against rho gives the two risks of f and g.
Part 2: on the nullspace line a v the observation law is mu itself, so the triangle
inequality gives |a| |v| at most twice the risk for every a, forcing the risk to be infinite.
-/

open MeasureTheory in
open OMA.S_mo_366743 in
theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  intro G _ _ h μ _ S T hT
  have hR : ∀ f ∈ S, ∫⁻ y, edist (T y) f ∂(obs h μ f) ≤ risk h μ S T := fun f hf =>
    le_iSup (fun f' : S => ∫⁻ y, edist (T y) f'.1 ∂(obs h μ f'.1)) ⟨f, hf⟩
  have hmeas : ∀ f : Image G, Measurable fun y => edist (T y) f :=
    fun f => hT.edist measurable_const
  refine ⟨?_, ?_⟩
  · intro f hf g hg ρ p q hp hq hfp hgq
    have hA : ∫⁻ y, p y * edist (T y) f ∂ρ ≤ risk h μ S T := by
      have := hR f hf
      rw [hfp, lintegral_withDensity_eq_lintegral_mul ρ hp (hmeas f)] at this
      exact this
    have hB : ∫⁻ y, q y * edist (T y) g ∂ρ ≤ risk h μ S T := by
      have := hR g hg
      rw [hgq, lintegral_withDensity_eq_lintegral_mul ρ hq (hmeas g)] at this
      exact this
    have hpt : ∀ y, edist f g * min (p y) (q y) ≤ p y * edist (T y) f + q y * edist (T y) g := by
      intro y
      calc edist f g * min (p y) (q y)
          ≤ (edist (T y) f + edist (T y) g) * min (p y) (q y) := by
            refine mul_le_mul' ?_ le_rfl
            calc edist f g ≤ edist f (T y) + edist (T y) g := edist_triangle _ _ _
              _ = edist (T y) f + edist (T y) g := by rw [edist_comm f]
        _ = edist (T y) f * min (p y) (q y) + edist (T y) g * min (p y) (q y) := add_mul _ _ _
        _ ≤ edist (T y) f * p y + edist (T y) g * q y :=
            add_le_add (mul_le_mul' le_rfl (min_le_left _ _)) (mul_le_mul' le_rfl (min_le_right _ _))
        _ = p y * edist (T y) f + q y * edist (T y) g := by rw [mul_comm (p y), mul_comm (q y)]
    calc edist f g * ∫⁻ y, min (p y) (q y) ∂ρ = ∫⁻ y, edist f g * min (p y) (q y) ∂ρ :=
          (lintegral_const_mul _ (hp.min hq)).symm
      _ ≤ ∫⁻ y, (p y * edist (T y) f + q y * edist (T y) g) ∂ρ := lintegral_mono hpt
      _ = ∫⁻ y, p y * edist (T y) f ∂ρ + ∫⁻ y, q y * edist (T y) g ∂ρ :=
          lintegral_add_left (hp.mul (hmeas f)) _
      _ ≤ risk h μ S T + risk h μ S T := add_le_add hA hB
      _ = 2 * risk h μ S T := (two_mul _).symm
  · rintro ⟨v, hv, hbv, hS⟩
    have hblur : ∀ a : ℝ, blur h (a • v) = 0 := by
      intro a
      have e : blur h (a • v) = a • blur h v := by
        ext p
        show ∑ q : G, (a • v) q * h (p - q) = a * ∑ q : G, v q * h (p - q)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      rw [e, hbv, smul_zero]
    have hobs : ∀ a : ℝ, obs h μ (a • v) = μ := by
      intro a
      show μ.map (fun n => blur h (a • v) + n) = μ
      rw [hblur a]
      simp only [zero_add]
      exact Measure.map_id'
    have hRa : ∀ a : ℝ, ∫⁻ y, edist (T y) (a • v) ∂μ ≤ risk h μ S T := by
      intro a
      have := hR (a • v) (hS a)
      rw [hobs a] at this
      exact this
    have hkey : ∀ a : ℝ, edist (a • v) (0 : Image G) ≤ 2 * risk h μ S T := by
      intro a
      have h0 := hRa 0
      rw [zero_smul] at h0
      calc edist (a • v) (0 : Image G) = ∫⁻ _, edist (a • v) (0 : Image G) ∂μ := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ y, (edist (T y) (a • v) + edist (T y) 0) ∂μ := by
            refine lintegral_mono fun y => ?_
            calc edist (a • v) (0 : Image G) ≤ edist (a • v) (T y) + edist (T y) 0 :=
                  edist_triangle _ _ _
              _ = edist (T y) (a • v) + edist (T y) 0 := by rw [edist_comm (a • v)]
        _ = ∫⁻ y, edist (T y) (a • v) ∂μ + ∫⁻ y, edist (T y) 0 ∂μ :=
            lintegral_add_left (hmeas _) _
        _ ≤ risk h μ S T + risk h μ S T := add_le_add (hRa a) h0
        _ = 2 * risk h μ S T := (two_mul _).symm
    by_contra hne
    have h2 : 2 * risk h μ S T ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hne
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hc : 0 ≤ (2 * risk h μ S T).toReal := ENNReal.toReal_nonneg
    have hk := (hkey (((2 * risk h μ S T).toReal + 1) / ‖v‖)).trans (ENNReal.ofReal_toReal h2).ge
    rw [edist_dist, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)), div_mul_cancel₀ _ hv'.ne',
      ENNReal.ofReal_le_ofReal_iff hc] at hk
    linarith
