import OMAStatements.S_arxiv_2101_12274
import Mathlib

/-!
Part 1: writing h = (Im z - Im w)/2, one has
|e^w - e^z|^2 = (e^{Re w} - e^{Re z})^2 + 4 e^{Re w + Re z} sin^2 h, so |e^w - e^z| ≥ 2 e^{-C} |sin h|.
Since |h| < π - ε/2, the bound |h| sin(ε/2) ≤ π |sin h| (Jordan's inequality below π/2, and
monotonicity of sin on [ε/2, π/2] above) gives the claim.
Part 2: induction on n, using
∏(1+l) (1+a) - e^{A+a} = (∏(1+l) - e^A)(1+a) - e^A (e^a - 1 - a), |1+a| ≤ e^{|a|}, |e^A| ≤ e^T and
|e^a - 1 - a| ≤ e^{|a|} - 1 - |a| ≤ |a|^2/2 e^{|a|} (the last one by monotonicity of a real function).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12274.main := by
  refine ⟨?_, ?_⟩
  · intro C ε _ hε hεπ z hz w hw
    obtain ⟨hzr, hzi1, hzi2⟩ := hz
    obtain ⟨hwr, hwi1, hwi2⟩ := hw
    have hs2 : 0 < Real.sin (ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (z.im - w.im) / 2 := ⟨_, rfl⟩
    have key : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi - ε / 2 →
        s * Real.sin (ε / 2) ≤ Real.pi * Real.sin s := by
      intro s hs0 hs1
      rcases le_total s (Real.pi / 2) with hs | hs
      · have h1 := Real.mul_le_sin hs0 hs
        have h2 := Real.sin_le_one (ε / 2)
        have h3 : Real.pi * (2 / Real.pi * s) = 2 * s := by
          linear_combination (2 * s) * (mul_inv_cancel₀ Real.pi_pos.ne')
        nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le,
          mul_le_mul_of_nonneg_left h2 hs0]
      · have h1 : Real.sin (ε / 2) ≤ Real.sin (Real.pi - s) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
            (by linarith)
        rw [Real.sin_pi_sub] at h1
        nlinarith [mul_le_mul_of_nonneg_right (show s ≤ Real.pi by linarith) hs2.le,
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    have hsh : |h| * Real.sin (ε / 2) ≤ Real.pi * |Real.sin h| := by
      rcases le_total 0 h with h0 | h0
      · have := key h h0 (by linarith)
        rw [abs_of_nonneg h0]
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.sin h)) Real.pi_pos.le]
      · have := key (-h) (by linarith) (by linarith)
        rw [Real.sin_neg] at this
        rw [abs_of_nonpos h0]
        nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self (-Real.sin h)).trans_eq (abs_neg _))
          Real.pi_pos.le]
    have hN2 : ‖Complex.exp w - Complex.exp z‖ ^ 2 = (Real.exp w.re - Real.exp z.re) ^ 2 +
        4 * (Real.exp w.re * Real.exp z.re) * Real.sin h ^ 2 := by
      have hc : Real.cos z.im * Real.cos w.im + Real.sin z.im * Real.sin w.im =
          1 - 2 * Real.sin h ^ 2 := by
        rw [← Real.cos_sub, show z.im - w.im = 2 * h by linarith, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq h]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im]
      linear_combination Real.exp w.re ^ 2 * Real.sin_sq_add_cos_sq w.im +
        Real.exp z.re ^ 2 * Real.sin_sq_add_cos_sq z.im - 2 * Real.exp w.re * Real.exp z.re * hc
    have ha : Real.exp (-C) ≤ Real.exp w.re := Real.exp_le_exp.2 (by linarith [(abs_le.1 hwr).1])
    have hb : Real.exp (-C) ≤ Real.exp z.re := Real.exp_le_exp.2 (by linarith [(abs_le.1 hzr).1])
    have hk : 0 < Real.exp (-C) := Real.exp_pos _
    have hN : 2 * Real.exp (-C) * |Real.sin h| ≤ ‖Complex.exp w - Complex.exp z‖ := by
      have hN0 : 0 ≤ ‖Complex.exp w - Complex.exp z‖ := norm_nonneg _
      have hsq : (2 * Real.exp (-C) * |Real.sin h|) ^ 2 ≤ ‖Complex.exp w - Complex.exp z‖ ^ 2 := by
        rw [hN2, mul_pow, mul_pow, sq_abs]
        have : Real.exp (-C) * Real.exp (-C) ≤ Real.exp w.re * Real.exp z.re :=
          mul_le_mul ha hb hk.le (Real.exp_pos _).le
        nlinarith [sq_nonneg (Real.exp w.re - Real.exp z.re),
          mul_le_mul_of_nonneg_right this (sq_nonneg (Real.sin h))]
      have hY : 0 ≤ 2 * Real.exp (-C) * |Real.sin h| := by positivity
      nlinarith
    have him : |(z - w).im| = 2 * |h| := by
      rw [Complex.sub_im, show z.im - w.im = 2 * h by linarith, abs_mul, abs_two]
    have he : Real.exp C * Real.exp (-C) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [him, div_mul_eq_mul_div, le_div_iff₀ hs2]
    calc 2 * |h| * Real.sin (ε / 2) ≤ 2 * (Real.pi * |Real.sin h|) := by linarith
      _ = Real.pi * Real.exp C * (2 * Real.exp (-C) * |Real.sin h|) := by
        linear_combination (-2 * Real.pi * |Real.sin h|) * he
      _ ≤ Real.pi * Real.exp C * ‖Complex.exp w - Complex.exp z‖ := by gcongr
  · have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * t / 2 * Real.exp t - Real.exp t + 1 + t)
        ((1 * t + t * 1) / 2 * Real.exp t + t * t / 2 * Real.exp t - Real.exp t + 1) t := by
      intro t
      exact ((((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).mul
        (Real.hasDerivAt_exp t)).sub (Real.hasDerivAt_exp t)).add_const 1).add (hasDerivAt_id' t)
    have hg : Monotone (fun t : ℝ => t * t / 2 * Real.exp t - Real.exp t + 1 + t) := by
      refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => ?_)
      rw [(hd t).deriv]
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le, Real.exp_pos t,
        mul_nonneg (mul_self_nonneg t) (Real.exp_pos t).le]
    have hreal : ∀ t : ℝ, 0 ≤ t → Real.exp t - 1 - t ≤ t ^ 2 / 2 * Real.exp t := by
      intro t ht
      have : 0 * 0 / 2 * Real.exp 0 - Real.exp 0 + 1 + 0 ≤
          t * t / 2 * Real.exp t - Real.exp t + 1 + t := hg ht
      rw [Real.exp_zero] at this
      nlinarith
    have hc : ∀ a : ℂ, ‖Complex.exp a - 1 - a‖ ≤ ‖a‖ ^ 2 / 2 * Real.exp ‖a‖ := by
      intro a
      have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum a 2
      have e1 : ∑ m ∈ Finset.range 2, a ^ m / (m.factorial : ℂ) = 1 + a := by
        simp [Finset.sum_range_succ]
      have e2 : ∑ m ∈ Finset.range 2, ‖a‖ ^ m / (m.factorial : ℝ) = 1 + ‖a‖ := by
        simp [Finset.sum_range_succ]
      rw [e1, e2, ← sub_sub, ← sub_sub] at h1
      exact h1.trans (hreal _ (norm_nonneg _))
    have step : ∀ (P A a : ℂ) (S T : ℝ), 0 ≤ S → ‖P - Complex.exp A‖ ≤ 1 / 2 * S * Real.exp T →
        ‖Complex.exp A‖ ≤ Real.exp T →
        ‖P * (1 + a) - Complex.exp (A + a)‖ ≤ 1 / 2 * (S + ‖a‖ ^ 2) * Real.exp (T + ‖a‖) := by
      intro P A a S T hS IH hAT
      have h1a : ‖1 + a‖ ≤ Real.exp ‖a‖ :=
        (norm_add_le _ _).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
      calc ‖P * (1 + a) - Complex.exp (A + a)‖
          = ‖(P - Complex.exp A) * (1 + a) + Complex.exp A * -(Complex.exp a - 1 - a)‖ := by
            congr 1
            rw [Complex.exp_add]
            ring
        _ ≤ ‖P - Complex.exp A‖ * ‖1 + a‖ + ‖Complex.exp A‖ * ‖Complex.exp a - 1 - a‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_neg]
        _ ≤ (1 / 2 * S * Real.exp T) * Real.exp ‖a‖ +
            Real.exp T * (‖a‖ ^ 2 / 2 * Real.exp ‖a‖) :=
            add_le_add (mul_le_mul IH h1a (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) hS) (Real.exp_pos _).le))
              (mul_le_mul hAT (hc a) (norm_nonneg _) (Real.exp_pos _).le)
        _ = 1 / 2 * (S + ‖a‖ ^ 2) * Real.exp (T + ‖a‖) := by
            rw [Real.exp_add]
            ring
    intro n
    induction n with
    | zero => intro l; simp
    | succ n ih =>
      intro l
      have IH : ‖∏ i : Fin n, (1 + l (Fin.castSucc i)) -
          Complex.exp (∑ i : Fin n, l (Fin.castSucc i))‖ ≤
          1 / 2 * (∑ i : Fin n, ‖l (Fin.castSucc i)‖ ^ 2) *
            Real.exp (∑ i : Fin n, ‖l (Fin.castSucc i)‖) := ih _
      have hAT : ‖Complex.exp (∑ i : Fin n, l (Fin.castSucc i))‖ ≤
          Real.exp (∑ i : Fin n, ‖l (Fin.castSucc i)‖) :=
        (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (norm_sum_le _ _))
      have hS : 0 ≤ ∑ i : Fin n, ‖l (Fin.castSucc i)‖ ^ 2 :=
        Finset.sum_nonneg (fun i _ => by positivity)
      simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      exact step _ _ _ _ _ hS IH hAT
