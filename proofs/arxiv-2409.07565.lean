import OMAStatements.S_arxiv_2409_07565
import Mathlib

/-!
Part 1: expand the fourth powers noncommutatively and use cyclicity of the trace.
Part 2: with s = sqrt(1+24g), clear denominators; a polynomial identity modulo s^2 = 1+24g.
Parts 3-5: at g = -1/24 + h one has s = sqrt 24 * sqrt h, and the quotients are continuous
functions of q = sqrt h on (0, oo) that extend continuously to q = 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  have hk : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have key : ∀ h : ℝ, 0 < h → OMA.S_arxiv_2409_07565.freeEnergyDerivative
      (OMA.S_arxiv_2409_07565.critical + h) =
      -4 * (1 + 3 * (Real.sqrt 24 * Real.sqrt h)) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3 := by
    intro h _
    simp only [OMA.S_arxiv_2409_07565.freeEnergyDerivative, OMA.S_arxiv_2409_07565.critical]
    rw [show (1:ℝ) + 24 * (-1 / 24 + h) = 24 * h by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 24) h]
  have hsq : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mono_right
      (le_of_eq (congrArg nhds Real.sqrt_zero))
  have alg4 : ∀ q : ℝ, 0 < q →
      4 * Real.sqrt 24 ^ 2 * q * (3 + Real.sqrt 24 * q) / (1 + Real.sqrt 24 * q) ^ 3 =
      (-4 * (1 + 3 * (Real.sqrt 24 * q)) / (1 + Real.sqrt 24 * q) ^ 3 + 4) / q := by
    intro q hq
    have hB : (1 + Real.sqrt 24 * q) ^ 3 ≠ 0 := by positivity
    have hB' := mul_inv_cancel₀ hB
    rw [div_eq_div_iff hB hq.ne']
    linear_combination (4 * (1 + 3 * (Real.sqrt 24 * q))) * hB'
  have alg5 : ∀ q : ℝ, 0 < q →
      -Real.sqrt 24 ^ 3 * (32 + 36 * Real.sqrt 24 * q + 12 * Real.sqrt 24 ^ 2 * q ^ 2) /
        (1 + Real.sqrt 24 * q) ^ 3 =
      (-4 * (1 + 3 * (Real.sqrt 24 * q)) / (1 + Real.sqrt 24 * q) ^ 3 + 4 - 288 * q ^ 2) /
        (q ^ 2 * q) := by
    intro q hq
    have hB : (1 + Real.sqrt 24 * q) ^ 3 ≠ 0 := by positivity
    have hB' := mul_inv_cancel₀ hB
    rw [div_eq_div_iff hB (by positivity)]
    linear_combination (4 * (1 + 3 * (Real.sqrt 24 * q))) * hB' +
      (-12 * q ^ 2 * (1 + Real.sqrt 24 * q) ^ 3) * hk
  have h4 : Tendsto (fun h : ℝ => (OMA.S_arxiv_2409_07565.freeEnergyDerivative
      (OMA.S_arxiv_2409_07565.critical + h) + 4) / Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ =>
        4 * Real.sqrt 24 ^ 2 * q * (3 + Real.sqrt 24 * q) / (1 + Real.sqrt 24 * q) ^ 3) 0 :=
      ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by norm_num)
    have hv : 4 * Real.sqrt 24 ^ 2 * 0 * (3 + Real.sqrt 24 * 0) /
        (1 + Real.sqrt 24 * 0) ^ 3 = 0 := by simp
    refine ((hc.tendsto.mono_right (le_of_eq (congrArg nhds hv))).comp hsq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    rw [key h hh']
    exact alg4 _ (Real.sqrt_pos.2 hh')
  have h5 : Tendsto (fun h : ℝ => (OMA.S_arxiv_2409_07565.freeEnergyDerivative
      (OMA.S_arxiv_2409_07565.critical + h) + 4 - 288 * h) / (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
    have hc : ContinuousAt (fun q : ℝ =>
        -Real.sqrt 24 ^ 3 * (32 + 36 * Real.sqrt 24 * q + 12 * Real.sqrt 24 ^ 2 * q ^ 2) /
          (1 + Real.sqrt 24 * q) ^ 3) 0 :=
      ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by norm_num)
    have hv : -Real.sqrt 24 ^ 3 * (32 + 36 * Real.sqrt 24 * 0 + 12 * Real.sqrt 24 ^ 2 * 0 ^ 2) /
        (1 + Real.sqrt 24 * 0) ^ 3 = -768 * Real.sqrt 24 := by
      rw [show (1:ℝ) + Real.sqrt 24 * 0 = 1 by ring, one_pow, div_one]
      linear_combination (-32 * Real.sqrt 24) * hk
    refine ((hc.tendsto.mono_right (le_of_eq (congrArg nhds hv))).comp hsq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    rw [key h hh']
    have := alg5 (Real.sqrt h) (Real.sqrt_pos.2 hh')
    rw [Real.sq_sqrt hh'.le] at this
    simp only [Function.comp_apply, Real.sq_sqrt hh'.le]
    exact this
  refine ⟨?_, ?_, ?_, h4, h5⟩
  · intro R _ _ tr htr g A B
    have hc2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have e2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * (tr (A ^ 2) + tr (B ^ 2)) := by
      have : (A + B) ^ 2 + (A - B) ^ 2 = A ^ 2 + A ^ 2 + (B ^ 2 + B ^ 2) := by noncomm_ring
      rw [← map_add, this, map_add, map_add, map_add]
      ring
    have c1 : tr (A * B ^ 2 * A) = tr (A ^ 2 * B ^ 2) := by
      rw [htr (A * B ^ 2) A, ← mul_assoc, ← sq]
    have c2 : tr (B * A ^ 2 * B) = tr (A ^ 2 * B ^ 2) := by
      rw [htr (B * A ^ 2) B, ← mul_assoc, ← sq, htr (B ^ 2) (A ^ 2)]
    have c3 : tr (B ^ 2 * A ^ 2) = tr (A ^ 2 * B ^ 2) := htr _ _
    have c4 : tr (B * A * B * A) = tr (A * B * A * B) := by
      rw [htr (B * A * B) A]
      simp only [mul_assoc]
    have e4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
        2 * (tr (A ^ 4) + tr (B ^ 4)) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
      have : (A + B) ^ 4 + (A - B) ^ 4 = A ^ 4 + A ^ 4 + (B ^ 4 + B ^ 4) +
          (A ^ 2 * B ^ 2 + A ^ 2 * B ^ 2) + (A * B * A * B + A * B * A * B) +
          (A * B ^ 2 * A + A * B ^ 2 * A) + (B * A ^ 2 * B + B * A ^ 2 * B) +
          (B * A * B * A + B * A * B * A) + (B ^ 2 * A ^ 2 + B ^ 2 * A ^ 2) := by noncomm_ring
      rw [← map_add, this]
      simp only [map_add]
      rw [c1, c2, c3, c4]
      ring
    simp only [OMA.S_arxiv_2409_07565.singleAction, OMA.S_arxiv_2409_07565.doubleAction,
      smul_pow, map_smul, smul_eq_mul, map_add]
    linear_combination (-((Real.sqrt 2)⁻¹ ^ 2) / 2) * e2 +
      (-(g / 2) * (Real.sqrt 2)⁻¹ ^ 4) * e4 +
      (-(tr (A ^ 2) + tr (B ^ 2)) - 2 * (1 + 2 * (Real.sqrt 2)⁻¹ ^ 2) *
        (g / 4 * (tr (A ^ 4) + tr (B ^ 4)) + g * tr (A ^ 2 * B ^ 2) +
          g / 2 * tr (A * B * A * B))) * hc2
  · intro g hg hg0
    have hg' : (-1 / 24 : ℝ) < g := hg
    have hpos : 0 ≤ 1 + 24 * g := by linarith
    have hs : Real.sqrt (1 + 24 * g) ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos
    have hB : 1 + Real.sqrt (1 + 24 * g) ≠ 0 := by positivity
    have hu := mul_inv_cancel₀ hB
    simp only [OMA.S_arxiv_2409_07565.freeEnergyDerivative,
      OMA.S_arxiv_2409_07565.secondMoment]
    rw [div_eq_div_iff (pow_ne_zero 3 hB) (mul_ne_zero two_ne_zero hg0)]
    linear_combination ((1 + 3 * Real.sqrt (1 + 24 * g)) / 3) * hs +
      ((4 * (1 + Real.sqrt (1 + 24 * g)) *
          (1 + (1 + Real.sqrt (1 + 24 * g)) * (1 + Real.sqrt (1 + 24 * g))⁻¹) -
        8 * (1 + Real.sqrt (1 + 24 * g)) ^ 2) / 3) * hu
  · intro c d hcd
    have hF : Tendsto (fun h => OMA.S_arxiv_2409_07565.freeEnergyDerivative
        (OMA.S_arxiv_2409_07565.critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
      have := (h4.mul hsq).sub_const 4
      rw [zero_mul, zero_sub] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hh').ne']
      ring
    have hFc : Tendsto (fun h => OMA.S_arxiv_2409_07565.freeEnergyDerivative
        (OMA.S_arxiv_2409_07565.critical + h)) (𝓝[>] 0) (𝓝 c) := by
      have := (hcd.mul hsq).add_const c
      rw [mul_zero, zero_add] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hh').ne']
      ring
    have hc : c = -4 := tendsto_nhds_unique hFc hF
    subst hc
    have h4' : Tendsto (fun h : ℝ => (OMA.S_arxiv_2409_07565.freeEnergyDerivative
        (OMA.S_arxiv_2409_07565.critical + h) - -4) / Real.sqrt h) (𝓝[>] 0) (𝓝 0) :=
      h4.congr' (Eventually.of_forall fun h => by ring)
    exact ⟨rfl, tendsto_nhds_unique hcd h4'⟩
