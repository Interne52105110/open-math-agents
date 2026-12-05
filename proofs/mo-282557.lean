import OMAStatements.S_mo_282557
import Mathlib

/-!
Every part is an explicit computation with the characteristic formula. With b = 0 the forcing
term vanishes, which gives the decay bound and rules out both approximate and null
controllability (the zero state stays zero, and the constant state 1 decays to exp (-T)).
With a = 0 and b = 1, the forcing f (s, z) = (v (z + (T - s)) - u (z - s)) / T is constant
along characteristics and steers u to v exactly. Without forcing, the constant state 1 stays 1.
-/

open OMA.S_mo_282557 in
theorem OMA.solution : type_of% @OMA.S_mo_282557.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u t _ x
    have h : sol (-1) 0 u 0 t x = Real.exp (-t) * u (x - (t : X)) := by
      simp [sol]
    rw [h, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.norm_eq_abs]
    exact u.norm_coe_le_norm _
  · intro T _ h
    obtain ⟨f, hf⟩ := h (ContinuousMap.const X 1) 1 one_pos
    have h0 := hf 0
    simp [sol] at h0
  · intro T _ h
    obtain ⟨f, hf⟩ := h (ContinuousMap.const X 1)
    have h0 := hf 0
    simp [sol] at h0
  · intro T hT u v
    have hq : Continuous (fun r : ℝ => (r : X)) := AddCircle.continuous_mk' (1 : ℝ)
    refine ⟨⟨fun p => (v (p.2 + ((T - p.1 : ℝ) : X)) - u (p.2 - (p.1 : X))) / T, ?_⟩, ?_⟩
    · exact ((v.continuous.comp (continuous_snd.add (hq.comp (continuous_const.sub
        continuous_fst)))).sub (u.continuous.comp (continuous_snd.sub
        (hq.comp continuous_fst)))).div_const T
    · intro x
      have hc : ∀ s : ℝ, x - ((T - s : ℝ) : X) - (s : X) = x - (T : X) := by
        intro s
        rw [AddCircle.coe_sub]
        abel
      have key : (fun s : ℝ => Real.exp (0 * (T - s)) * 1 *
          ((v (x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X)) - u (x - ((T - s : ℝ) : X) - (s : X)))
            / T)) = fun _ => (v x - u (x - (T : X))) / T := by
        funext s
        rw [sub_add_cancel, hc, zero_mul, Real.exp_zero, one_mul, one_mul]
      show Real.exp (0 * T) * u (x - (T : X)) + ∫ s in (0 : ℝ)..T, Real.exp (0 * (T - s)) * 1 *
          ((v (x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X)) - u (x - ((T - s : ℝ) : X) - (s : X)))
            / T) = v x
      rw [key, intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_mul, Real.exp_zero,
        one_mul]
      linear_combination (v x - u (x - (T : X))) * (mul_inv_cancel₀ hT.ne')
  · intro h
    have h1 := h (ContinuousMap.const X 1)
    have e : (fun t => sol 0 1 (ContinuousMap.const X 1) 0 t 0) = fun _ => (1 : ℝ) := by
      funext t
      simp [sol]
    rw [e] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
