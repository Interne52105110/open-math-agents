import OMAStatements.S_mo_90847
import Mathlib

/-!
Part 1: with w = γ^2, the cone length is half the Euclidean length of w, which runs from 1 to -1.
By the intermediate value theorem Re w(t₀) = 0 for some t₀, and Im w(t₀) ≠ 0 since γ avoids 0,
so the two chords 1 → w(t₀) → -1 have length > 1 each.
Part 2: γ = √g(t) · exp(iπt/2) with g = (1-δ)(1-2t)^(2N+2) + δ; the length is bounded by
∫ (|g'| + π g)/2, computed exactly on [0,1/2] and [1/2,1]; radial homotopy to exp(iπt/2).
Part 3: (γ²)'' = 0 forces γ² = 1 - 2t on [0,1], so γ(1/2) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_90847.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hd hc h0 h1 hne
    have hcont : ContinuousOn γ (Set.Icc 0 1) := fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt
    have hw : ∀ t ∈ Set.Icc (0:ℝ) 1,
        HasDerivAt (fun s => γ s ^ 2) (2 * γ t * deriv γ t) t := by
      intro t ht
      have e : (fun s => γ s ^ 2) = fun s => γ s * γ s := funext fun s => sq (γ s)
      rw [e]
      exact ((hd t ht).hasDerivAt.mul (hd t ht).hasDerivAt).congr_deriv (by ring)
    have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        ‖γ b ^ 2 - γ a ^ 2‖ ≤ 2 * ∫ t in a..b, ‖γ t‖ * ‖deriv γ t‖ := by
      intro a b ha hab hb
      have hsub : Set.uIcc a b ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc ha hb
      have hFTC : ∫ t in a..b, 2 * γ t * deriv γ t = γ b ^ 2 - γ a ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => γ s ^ 2) (fun t ht => hw t (hsub ht))
          (((continuousOn_const.mul hcont).mul hc).mono hsub).intervalIntegrable
      rw [← hFTC, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
      congr 1
      ext t
      rw [norm_mul, norm_mul, mul_assoc]
      norm_num
    have hre : ContinuousOn (fun t => (γ t ^ 2).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn (hcont.pow 2)
    obtain ⟨t₀, ht₀, hre0⟩ : ∃ t₀ ∈ Set.Icc (0:ℝ) 1, (γ t₀ ^ 2).re = 0 :=
      intermediate_value_Icc' zero_le_one hre (by
        show (0:ℝ) ∈ Set.Icc (γ 1 ^ 2).re (γ 0 ^ 2).re
        rw [h0, h1]
        norm_num)
    have hy : (γ t₀ ^ 2).im ≠ 0 := by
      intro hy0
      apply hne t₀ ht₀
      have h2 : γ t₀ ^ 2 = 0 := Complex.ext (by rw [hre0, Complex.zero_re])
        (by rw [hy0, Complex.zero_im])
      exact (pow_eq_zero_iff two_ne_zero).mp h2
    have hyp : 0 < (γ t₀ ^ 2).im ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy))
    have hA : 1 < ‖γ t₀ ^ 2 - γ 0 ^ 2‖ := by
      have hsq : ‖γ t₀ ^ 2 - γ 0 ^ 2‖ ^ 2 = 1 + (γ t₀ ^ 2).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, h0]
        simp only [one_pow, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre0]
        ring
      nlinarith [norm_nonneg (γ t₀ ^ 2 - γ 0 ^ 2)]
    have hB : 1 < ‖γ 1 ^ 2 - γ t₀ ^ 2‖ := by
      have hsq : ‖γ 1 ^ 2 - γ t₀ ^ 2‖ ^ 2 = 1 + (γ t₀ ^ 2).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, h1]
        simp only [Complex.I_sq, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, hre0]
        ring
      nlinarith [norm_nonneg (γ 1 ^ 2 - γ t₀ ^ 2)]
    have hcn : ContinuousOn (fun t => ‖γ t‖ * ‖deriv γ t‖) (Set.Icc 0 1) :=
      hcont.norm.mul hc.norm
    have i1 : IntervalIntegrable (fun t => ‖γ t‖ * ‖deriv γ t‖) MeasureTheory.volume 0 t₀ :=
      (hcn.mono (by
        rw [Set.uIcc_of_le ht₀.1]
        exact Set.Icc_subset_Icc le_rfl ht₀.2)).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => ‖γ t‖ * ‖deriv γ t‖) MeasureTheory.volume t₀ 1 :=
      (hcn.mono (by
        rw [Set.uIcc_of_le ht₀.2]
        exact Set.Icc_subset_Icc ht₀.1 le_rfl)).intervalIntegrable
    have e1 := hint 0 t₀ le_rfl ht₀.1 ht₀.2
    have e2 := hint t₀ 1 ht₀.1 ht₀.2 le_rfl
    show 1 < ∫ t in (0:ℝ)..1, ‖γ t‖ * ‖deriv γ t‖
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    linarith
  · have hE0 : Complex.exp (((Real.pi * 0 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    have hEI : Complex.exp (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show ((Real.pi * 1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by simp]
      exact Complex.exp_pi_div_two_mul_I
    have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) *
          (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi * 1 / 2) t :=
        ((hasDerivAt_id' t).const_mul Real.pi).div_const 2
      exact (h1.ofReal_comp.mul_const Complex.I).cexp
    have gen : ∀ (a r : ℝ) (e c : ℂ), ‖e‖ = 1 →
        ‖(a:ℂ) * e + (r:ℂ) * (e * c)‖ ≤ |a| + |r| * ‖c‖ := by
      intro a r e c he
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, he, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      ring
    have hcI : ‖(((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I)‖ = Real.pi / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      ring
    have key : ∀ g gd : ℝ → ℝ, (∀ t, HasDerivAt g (gd t) t) → Continuous gd →
        (∀ t, 0 < g t) → g 0 = 1 → g 1 = 1 →
        ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
          (∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ 0) ∧
          OMA.S_mo_90847.HomotopicInPuncturedPlane
            (fun t => Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I)) γ ∧
          OMA.S_mo_90847.coneLength γ ≤ ∫ t in (0:ℝ)..1, (|gd t| + Real.pi * g t) / 2 := by
      intro g gd hg hgd gpos g0 g1
      have gcont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
      have gC : ContDiff ℝ 1 g := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun t => (hg t).differentiableAt, ?_⟩
        rw [show deriv g = gd from funext fun t => (hg t).deriv]
        exact hgd
      obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → ℂ, γ = fun t =>
          ((Real.sqrt (g t) : ℝ) : ℂ) * Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) :=
        ⟨_, rfl⟩
      have hγC : ContDiff ℝ 1 γ := by
        have hs : ContDiff ℝ 1 (fun t => Real.sqrt (g t)) := gC.sqrt fun t => (gpos t).ne'
        have hlin : ContDiff ℝ 1 (fun t : ℝ => Real.pi * t / 2) :=
          (contDiff_const.mul contDiff_id).div_const 2
        rw [hγdef]
        exact (Complex.ofRealCLM.contDiff.comp hs).mul
          (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const))
      have hγd : ∀ t, HasDerivAt γ
          ((((gd t / (2 * Real.sqrt (g t))) : ℝ) : ℂ) *
              Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) +
            ((Real.sqrt (g t) : ℝ) : ℂ) * (Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) *
              (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I))) t := by
        intro t
        rw [hγdef]
        exact ((hg t).sqrt (gpos t).ne').ofReal_comp.mul (hE t)
      have hb : ∀ t, ‖γ t‖ * ‖deriv γ t‖ ≤ (|gd t| + Real.pi * g t) / 2 := by
        intro t
        have hgt := gpos t
        have hspos : 0 < Real.sqrt (g t) := Real.sqrt_pos.2 hgt
        have hsq : Real.sqrt (g t) * Real.sqrt (g t) = g t := Real.mul_self_sqrt hgt.le
        have n1 : ‖γ t‖ = Real.sqrt (g t) := by
          rw [hγdef]
          show ‖((Real.sqrt (g t) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I)‖ = Real.sqrt (g t)
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hspos]
        have h2 := gen (gd t / (2 * Real.sqrt (g t))) (Real.sqrt (g t))
          (Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I))
          (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I) (Complex.norm_exp_ofReal_mul_I _)
        rw [hcI, abs_of_pos hspos, abs_div,
          abs_of_pos (mul_pos two_pos hspos)] at h2
        rw [(hγd t).deriv, n1]
        refine (mul_le_mul_of_nonneg_left h2 hspos.le).trans (le_of_eq ?_)
        linear_combination (|gd t| / 2) * (mul_inv_cancel₀ hspos.ne') + (Real.pi / 2) * hsq
      refine ⟨γ, hγC, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hγdef]
        show ((Real.sqrt (g 0) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * 0 / 2 : ℝ) : ℂ) * Complex.I) = 1
        rw [hE0, g0, Real.sqrt_one]
        simp
      · rw [hγdef]
        show ((Real.sqrt (g 1) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I
        rw [hEI, g1, Real.sqrt_one]
        simp
      · intro t _
        rw [hγdef]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (gpos t)).ne')
          (Complex.exp_ne_zero _)
      · have hs : Continuous (fun t => Real.sqrt (g t)) := gcont.sqrt
        refine ⟨fun p => (((1 - p.1) + p.1 * Real.sqrt (g p.2) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * p.2 / 2 : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_, ?_⟩
        · apply Continuous.continuousOn
          exact (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).add
            (continuous_fst.mul (hs.comp continuous_snd)))).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_snd).div_const 2)).mul continuous_const))
        · intro t _
          rw [hγdef]
          constructor <;> simp
        · intro s _
          constructor
          · show ((((1 - s) + s * Real.sqrt (g 0) : ℝ)) : ℂ) *
              Complex.exp (((Real.pi * 0 / 2 : ℝ) : ℂ) * Complex.I) = 1
            rw [hE0]
            simp only [g0, Real.sqrt_one, mul_one, sub_add_cancel, Complex.ofReal_one]
          · show ((((1 - s) + s * Real.sqrt (g 1) : ℝ)) : ℂ) *
              Complex.exp (((Real.pi * 1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I
            rw [hEI]
            simp only [g1, Real.sqrt_one, mul_one, sub_add_cancel, Complex.ofReal_one, one_mul]
        · intro s hs t _
          have hr := Real.sqrt_pos.2 (gpos t)
          have hpos : 0 < (1 - s) + s * Real.sqrt (g t) := by
            rcases hs.2.lt_or_eq with h | h
            · nlinarith [mul_nonneg hs.1 hr.le]
            · subst h
              linarith
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _)
      · have c1 : Continuous (fun t => ‖γ t‖ * ‖deriv γ t‖) :=
          hγC.continuous.norm.mul (hγC.continuous_deriv le_rfl).norm
        have c2 : Continuous (fun t => (|gd t| + Real.pi * g t) / 2) :=
          ((continuous_abs.comp hgd).add (continuous_const.mul gcont)).div_const 2
        exact intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable _ _)
          (c2.intervalIntegrable _ _) (fun t _ => hb t)
    refine ⟨fun t => Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I),
      fun t _ => Complex.exp_ne_zero _, hE0, hEI, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
    have hN3 : (0:ℝ) < 2 * N + 3 := by positivity
    obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ * (2 * N + 3) = 1 :=
      ⟨1 / (2 * N + 3), div_mul_cancel₀ 1 hN3.ne'⟩
    have hNε : 3 < N * ε := by
      rw [div_lt_iff₀ hε] at hN
      linarith
    have hδpos : 0 < δ := by nlinarith
    have hδ1 : δ < 1 := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have hδε : 3 * δ < ε := by nlinarith [mul_pos hε hN3]
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun t => (1 - δ) * (1 - 2 * t) ^ (2 * N + 2) + δ :=
      ⟨_, rfl⟩
    obtain ⟨gd, hgddef⟩ : ∃ gd : ℝ → ℝ,
        gd = fun t => -(2 * (2 * (N:ℝ) + 2) * (1 - δ)) * (1 - 2 * t) ^ (2 * N + 1) := ⟨_, rfl⟩
    obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ,
        G = fun t => -((1 - δ) * δ / 2) * (1 - 2 * t) ^ (2 * N + 3) + δ * t := ⟨_, rfl⟩
    have hg : ∀ t, HasDerivAt g (gd t) t := by
      intro t
      rw [hgdef, hgddef]
      have h := ((((hasDerivAt_id' t).const_mul (2:ℝ)).const_sub 1).fun_pow (2 * N + 2)).const_mul
        (1 - δ) |>.add_const δ
      refine h.congr_deriv ?_
      rw [show 2 * N + 2 - 1 = 2 * N + 1 by omega]
      push_cast
      ring
    have hG : ∀ t, HasDerivAt G (g t) t := by
      intro t
      rw [hGdef, hgdef]
      have h := ((((hasDerivAt_id' t).const_mul (2:ℝ)).const_sub 1).fun_pow (2 * N + 3)).const_mul
        (-((1 - δ) * δ / 2)) |>.add ((hasDerivAt_id' t).const_mul δ)
      refine h.congr_deriv ?_
      rw [show 2 * N + 3 - 1 = 2 * N + 2 by omega]
      push_cast
      linear_combination ((1 - δ) * (1 - 2 * t) ^ (2 * N + 2)) * hδd
    have hgdc : Continuous gd := by
      rw [hgddef]
      fun_prop
    have gcont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
    have gpos : ∀ t, 0 < g t := by
      intro t
      rw [hgdef]
      have := Even.pow_nonneg (⟨N + 1, by ring⟩ : Even (2 * N + 2)) (1 - 2 * t)
      nlinarith [mul_nonneg (sub_pos.2 hδ1).le this]
    have g0 : g 0 = 1 := by
      simp only [hgdef]
      rw [show (1:ℝ) - 2 * 0 = 1 by norm_num, one_pow]
      ring
    have g1 : g 1 = 1 := by
      simp only [hgdef]
      rw [show (1:ℝ) - 2 * 1 = -1 by norm_num, (Even.neg_one_pow (⟨N + 1, by ring⟩ : Even (2 * N + 2)))]
      ring
    have gh : g (1/2) = δ := by
      simp only [hgdef]
      rw [show (1:ℝ) - 2 * (1/2) = 0 by norm_num, zero_pow (by omega)]
      ring
    have G0 : G 0 = -((1 - δ) * δ / 2) := by
      simp only [hGdef]
      rw [show (1:ℝ) - 2 * 0 = 1 by norm_num, one_pow]
      ring
    have G1 : G 1 = (1 - δ) * δ / 2 + δ := by
      simp only [hGdef]
      rw [show (1:ℝ) - 2 * 1 = -1 by norm_num, (Odd.neg_one_pow (⟨N + 1, by ring⟩ : Odd (2 * N + 3)))]
      ring
    have Gh : G (1/2) = δ / 2 := by
      simp only [hGdef]
      rw [show (1:ℝ) - 2 * (1/2) = 0 by norm_num, zero_pow (by omega)]
      ring
    have hc0 : 0 ≤ 2 * (2 * (N:ℝ) + 2) * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have gdneg : ∀ x : ℝ, x ≤ 1/2 → gd x ≤ 0 := by
      intro x hx
      rw [hgddef]
      have hu : 0 ≤ (1 - 2 * x) ^ (2 * N + 1) := pow_nonneg (by linarith) _
      nlinarith [mul_nonneg hc0 hu]
    have gdpos : ∀ x : ℝ, 1/2 ≤ x → 0 ≤ gd x := by
      intro x hx
      rw [hgddef]
      have hev : 0 ≤ (1 - 2 * x) ^ (2 * N) := Even.pow_nonneg (⟨N, by ring⟩ : Even (2 * N)) _
      have hp : (1 - 2 * x) ^ (2 * N + 1) ≤ 0 := by
        rw [pow_succ]
        nlinarith [mul_nonneg hev (by linarith : (0:ℝ) ≤ 2 * x - 1)]
      nlinarith [mul_nonneg hc0 (neg_nonneg.2 hp)]
    obtain ⟨γ, hγ1, hγ0, hγI, hne, hhom, hlen⟩ := key g gd hg hgdc gpos g0 g1
    refine ⟨γ, hγ1, hγ0, hγI, hne, hhom, lt_of_le_of_lt hlen ?_⟩
    have cf : Continuous (fun t => (|gd t| + Real.pi * g t) / 2) :=
      ((continuous_abs.comp hgdc).add (continuous_const.mul gcont)).div_const 2
    have cf1 : Continuous (fun t => (-gd t + Real.pi * g t) / 2) :=
      ((hgdc.neg).add (continuous_const.mul gcont)).div_const 2
    have cf2 : Continuous (fun t => (gd t + Real.pi * g t) / 2) :=
      (hgdc.add (continuous_const.mul gcont)).div_const 2
    have I1 : ∫ t in (0:ℝ)..(1/2), (|gd t| + Real.pi * g t) / 2 =
        (-g (1/2) + Real.pi * G (1/2)) / 2 - (-g 0 + Real.pi * G 0) / 2 := by
      have hcongr : ∫ t in (0:ℝ)..(1/2), (|gd t| + Real.pi * g t) / 2 =
          ∫ t in (0:ℝ)..(1/2), (-gd t + Real.pi * g t) / 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1/2 by norm_num)] at hx
        simp only [abs_of_nonpos (gdneg x hx.2)]
      rw [hcongr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (-g t + Real.pi * G t) / 2)
        (fun t _ => (((hg t).neg).add ((hG t).const_mul Real.pi)).div_const 2)
        (cf1.intervalIntegrable _ _)
    have I2 : ∫ t in (1/2:ℝ)..1, (|gd t| + Real.pi * g t) / 2 =
        (g 1 + Real.pi * G 1) / 2 - (g (1/2) + Real.pi * G (1/2)) / 2 := by
      have hcongr : ∫ t in (1/2:ℝ)..1, (|gd t| + Real.pi * g t) / 2 =
          ∫ t in (1/2:ℝ)..1, (gd t + Real.pi * g t) / 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (show (1/2:ℝ) ≤ 1 by norm_num)] at hx
        simp only [abs_of_nonneg (gdpos x hx.1)]
      rw [hcongr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (g t + Real.pi * G t) / 2)
        (fun t _ => ((hg t).add ((hG t).const_mul Real.pi)).div_const 2)
        (cf2.intervalIntegrable _ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 (1/2))
      (cf.intervalIntegrable (1/2) 1), I1, I2, g0, g1, gh, G0, G1, Gh]
    nlinarith [mul_pos (sub_pos.2 Real.pi_lt_four) hδpos,
      mul_nonneg Real.pi_pos.le (sq_nonneg δ)]
  · rintro ⟨γ, hγ, h0, h1, hne, hdd⟩
    have hf : ContDiff ℝ 2 (fun s => γ s ^ 2) := hγ.pow 2
    have hD1 : Differentiable ℝ (fun s => γ s ^ 2) := hf.differentiable (by norm_num)
    have hD2 : Differentiable ℝ (deriv (fun s => γ s ^ 2)) := hf.differentiable_deriv_two
    obtain ⟨c, hc⟩ : ∃ c, c = deriv (fun s => γ s ^ 2) 0 := ⟨_, rfl⟩
    have hc1 : ∀ x ∈ Set.Icc (0:ℝ) 1, deriv (fun s => γ s ^ 2) x = deriv (fun s => γ s ^ 2) 0 :=
      constant_of_has_deriv_right_zero hD2.continuous.continuousOn
        (fun x hx => by
          have h := (hD2 x).hasDerivAt
          rw [hdd x (Set.Ico_subset_Icc_self hx)] at h
          exact h.hasDerivWithinAt)
    rw [← hc] at hc1
    have hc2 : ∀ x ∈ Set.Icc (0:ℝ) 1, γ x ^ 2 - (x:ℂ) * c = γ 0 ^ 2 - ((0:ℝ):ℂ) * c :=
      constant_of_has_deriv_right_zero (f := fun x : ℝ => γ x ^ 2 - (x:ℂ) * c)
        ((hD1.continuous.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        (fun x hx => by
          have h := (hD1 x).hasDerivAt.sub ((hasDerivAt_id' x).ofReal_comp.mul_const c)
          rw [hc1 x (Set.Ico_subset_Icc_self hx)] at h
          exact (h.congr_deriv (by rw [Complex.ofReal_one, one_mul, sub_self])).hasDerivWithinAt)
    have e1 := hc2 1 ⟨zero_le_one, le_rfl⟩
    have e2 := hc2 (1/2) ⟨by norm_num, by norm_num⟩
    rw [h1, h0] at e1
    rw [h0] at e2
    push_cast at e1 e2
    have h2 : γ (1/2) ^ 2 = 0 := by
      linear_combination e2 - (1/2:ℂ) * e1 + (1/2:ℂ) * Complex.I_sq
    exact hne (1/2) ⟨by norm_num, by norm_num⟩ ((pow_eq_zero_iff two_ne_zero).mp h2)
