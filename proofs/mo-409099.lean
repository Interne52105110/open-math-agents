import OMAStatements.S_mo_409099
import Mathlib

/-!
The Laplacian along coordinate lines scales like `r ^ 2 / C` under `x ↦ f (z + r • x) / C`
(chain rule for `t ↦ g (r * t)`, which holds unconditionally for `deriv`). The coefficient
identities are exponent arithmetic with real powers of a positive base; the degenerate
profile is the pair of constants `0` and `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409099.main := by
  have hlap : ∀ (N : ℕ) (f : OMA.S_mo_409099.Space N → ℝ) (z : OMA.S_mo_409099.Space N)
      (r C : ℝ) (x : OMA.S_mo_409099.Space N),
      OMA.S_mo_409099.lap (OMA.S_mo_409099.scaled f z r C) x
        = r ^ 2 / C * OMA.S_mo_409099.lap f (OMA.S_mo_409099.zoom z r x) := by
    intro N f z r C x
    simp only [OMA.S_mo_409099.lap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set g : ℝ → ℝ := fun τ => f (OMA.S_mo_409099.zoom z r x + τ • Pi.single i 1) with hg
    have e1 : (fun t : ℝ => OMA.S_mo_409099.scaled f z r C (x + t • Pi.single i 1))
        = fun t => g (r * t) / C := by
      funext t
      simp only [hg, OMA.S_mo_409099.scaled, OMA.S_mo_409099.zoom, smul_add, smul_smul,
        add_assoc]
    have e2 : deriv (fun t : ℝ => g (r * t) / C) = fun t => r / C * deriv g (r * t) := by
      funext t
      rw [deriv_div_const, deriv_comp_mul_left, smul_eq_mul]
      ring
    rw [e1, e2, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_zero]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N Ω u v p q s t hΩ z r A B _ hA hB U V x hx
    obtain ⟨hu, hv, h1, h2⟩ := hΩ _ hx
    constructor
    · show -OMA.S_mo_409099.lap (OMA.S_mo_409099.scaled u z r A) x
          = OMA.S_mo_409099.coeff r A B A p q * (u (OMA.S_mo_409099.zoom z r x) / A) ^ p
            * (v (OMA.S_mo_409099.zoom z r x) / B) ^ q
      have h1' : OMA.S_mo_409099.lap u (OMA.S_mo_409099.zoom z r x)
          = -(u (OMA.S_mo_409099.zoom z r x) ^ p * v (OMA.S_mo_409099.zoom z r x) ^ q) := by
        linarith
      have e1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hA p).ne'
      have e2 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hB q).ne'
      rw [hlap, Real.div_rpow hu.le hA.le, Real.div_rpow hv.le hB.le, OMA.S_mo_409099.coeff, h1']
      linear_combination
        (-(r ^ 2 * u (OMA.S_mo_409099.zoom z r x) ^ p * v (OMA.S_mo_409099.zoom z r x) ^ q
          * A⁻¹)) * e1
        + (-(r ^ 2 * u (OMA.S_mo_409099.zoom z r x) ^ p * v (OMA.S_mo_409099.zoom z r x) ^ q
          * A⁻¹) * (A ^ p * (A ^ p)⁻¹)) * e2
    · show -OMA.S_mo_409099.lap (OMA.S_mo_409099.scaled v z r B) x
          = OMA.S_mo_409099.coeff r A B B s t * (u (OMA.S_mo_409099.zoom z r x) / A) ^ s
            * (v (OMA.S_mo_409099.zoom z r x) / B) ^ t
      have h2' : OMA.S_mo_409099.lap v (OMA.S_mo_409099.zoom z r x)
          = -(u (OMA.S_mo_409099.zoom z r x) ^ s * v (OMA.S_mo_409099.zoom z r x) ^ t) := by
        linarith
      have e1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hA s).ne'
      have e2 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hB t).ne'
      rw [hlap, Real.div_rpow hu.le hA.le, Real.div_rpow hv.le hB.le, OMA.S_mo_409099.coeff, h2']
      linear_combination
        (-(r ^ 2 * u (OMA.S_mo_409099.zoom z r x) ^ s * v (OMA.S_mo_409099.zoom z r x) ^ t
          * B⁻¹)) * e1
        + (-(r ^ 2 * u (OMA.S_mo_409099.zoom z r x) ^ s * v (OMA.S_mo_409099.zoom z r x) ^ t
          * B⁻¹) * (A ^ s * (A ^ s)⁻¹)) * e2
  · intro p q s t hst T hT hlim r
    have hc : ∀ (m : ℕ) (α β : ℝ), OMA.S_mo_409099.coeff (r m) (T m) (T m) (T m) α β
        = T m ^ (-(p + q - 1) / 2 * 2 + α + β - 1) := by
      intro m α β
      have hx := hT m
      show (T m ^ (-(p + q - 1) / 2)) ^ 2 * T m ^ α * T m ^ β / T m = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        ← Real.rpow_sub_one hx.ne', Nat.cast_ofNat]
    refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
    · rw [hc, show -(p + q - 1) / 2 * 2 + p + q - 1 = (0:ℝ) by ring, Real.rpow_zero]
    · rw [hc]
      congr 1
      ring
    · have hf : (fun m => OMA.S_mo_409099.coeff (r m) (T m) (T m) (T m) s t)
          = fun m => T m ^ (-(p + q - (s + t))) := by
        funext m
        rw [hc]
        congr 1
        ring
      rw [hf]
      exact (tendsto_rpow_neg_atTop (y := p + q - (s + t)) (by linarith)).comp hlim
  · intro N p q hp
    refine ⟨fun _ => 0, fun _ => 1, by norm_num, fun x => ⟨le_rfl, zero_le_one, by norm_num, ?_, ?_⟩⟩
    · simp [OMA.S_mo_409099.lap, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · simp [OMA.S_mo_409099.lap]
  · intro p q s t D hD a b M hM
    have hk : ∀ a' b' c' α β : ℝ, OMA.S_mo_409099.coeff M⁻¹ (M ^ a') (M ^ b') (M ^ c') α β
        = M ^ (-2 + a' * α + b' * β - c') := by
      intro a' b' c' α β
      show (M⁻¹) ^ 2 * (M ^ a') ^ α * (M ^ b') ^ β / M ^ c' = _
      rw [show (M⁻¹) ^ 2 = M ^ (-2:ℝ) by rw [Real.rpow_neg hM.le, Real.rpow_two, inv_pow],
        ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le, ← Real.rpow_add hM, ← Real.rpow_add hM,
        ← Real.rpow_sub hM]
    have hD2 : (p - 1) * (t - 1) - q * s ≠ 0 := hD
    have e1 : -2 + a * p + b * q - a = 0 := by
      show -2 + 2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) * p
        + 2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) * q
        - 2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) = 0
      linear_combination 2 * inv_mul_cancel₀ hD2
    have e2 : -2 + a * s + b * t - b = 0 := by
      show -2 + 2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) * s
        + 2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) * t
        - 2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) = 0
      linear_combination 2 * inv_mul_cancel₀ hD2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hk, e1, Real.rpow_zero]
    · rw [hk, e2, Real.rpow_zero]
    · intro ha0 hb0 u v hu hv
      rw [Real.div_rpow hu (Real.rpow_nonneg hM.le a), Real.div_rpow hv (Real.rpow_nonneg hM.le b),
        ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le, mul_one_div_cancel ha0.ne',
        mul_one_div_cancel hb0.ne', Real.rpow_one, add_div]
