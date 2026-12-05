import OMAStatements.S_arxiv_2101_07405
import Mathlib

/-!
Part 1: `u` and `v` are continuous and positive on the compact interval, so they attain a
positive minimum and a maximum; take `C` the largest of the maxima and the inverse minima.
Part 2: let `p` be the derivative of `v` and `w = D p ^ 2 - v ^ 2 u`. Since `u = K exp v`,
`u' = u p`, and `p' = u v / D`, so `w' = - v ^ 2 u p` inside. Rolle gives `x0` with `p x0 = 0`;
`p` is monotone (its derivative is positive), so `p ≤ 0` before `x0` and `p ≥ 0` after it.
Hence `w` increases up to `x0` and decreases after, and `w ≤ w x0 = - v ^ 2 u < 0`.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_07405.main := by
  intro D M vStar u v hP
  have hD := hP.diffusion_pos
  have hJc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hJne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have huc : ContinuousOn u (Icc 0 1) := hP.u_regular.continuousOn
  have hvc : ContinuousOn v (Icc 0 1) := hP.v_regular.continuousOn
  have hupos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x := hP.u_positive
  have hvpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < v x := hP.v_positive
  refine ⟨?_, ?_⟩
  · obtain ⟨a1, ha1, hmin1⟩ := hJc.exists_isMinOn hJne huc
    obtain ⟨a2, ha2, hmin2⟩ := hJc.exists_isMinOn hJne hvc
    obtain ⟨b1, -, hmax1⟩ := hJc.exists_isMaxOn hJne huc
    obtain ⟨b2, -, hmax2⟩ := hJc.exists_isMaxOn hJne hvc
    have p1 := hupos a1 ha1
    have p2 := hvpos a2 ha2
    have c1 := le_max_left (max (u b1) (v b2)) (max (u a1)⁻¹ (v a2)⁻¹)
    have c2 := le_max_right (max (u b1) (v b2)) (max (u a1)⁻¹ (v a2)⁻¹)
    have c3 := le_max_left (u b1) (v b2)
    have c4 := le_max_right (u b1) (v b2)
    have c5 := le_max_left (u a1)⁻¹ (v a2)⁻¹
    have c6 := le_max_right (u a1)⁻¹ (v a2)⁻¹
    refine ⟨max (max (u b1) (v b2)) (max (u a1)⁻¹ (v a2)⁻¹),
      lt_of_lt_of_le (inv_pos.mpr p1) (c5.trans c2), fun x hx => ?_⟩
    have m1 : u a1 ≤ u x := isMinOn_iff.mp hmin1 x hx
    have m2 : v a2 ≤ v x := isMinOn_iff.mp hmin2 x hx
    have m3 : u x ≤ u b1 := isMaxOn_iff.mp hmax1 x hx
    have m4 : v x ≤ v b2 := isMaxOn_iff.mp hmax2 x hx
    refine ⟨(inv_le_of_inv_le₀ p1 (c5.trans c2)).trans m1, m3.trans (c3.trans c1),
      (inv_le_of_inv_le₀ p2 (c6.trans c2)).trans m2, m4.trans (c4.trans c1)⟩
  · have hUD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hpc : ContinuousOn (OMA.S_arxiv_2101_07405.profileDeriv v) (Icc 0 1) :=
      hP.v_regular.continuousOn_derivWithin hUD le_rfl
    have hveq : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (OMA.S_arxiv_2101_07405.profileDeriv v) (u x * v x / D) x := hP.v_equation
    have hvd : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt v (OMA.S_arxiv_2101_07405.profileDeriv v x) x := by
      intro x hx
      have hnhds : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
      have hdw : DifferentiableWithinAt ℝ v (Icc 0 1) x :=
        (hP.v_regular.differentiableOn one_ne_zero) x (Ioo_subset_Icc_self hx)
      have := (hdw.differentiableAt hnhds).hasDerivAt
      rw [← derivWithin_of_mem_nhds hnhds] at this
      exact this
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, u x = K * Real.exp (v x) :=
      ⟨_, hP.u_formula⟩
    have hv01 : v 0 = v 1 := by rw [hP.v_left, hP.v_right]
    set p := OMA.S_arxiv_2101_07405.profileDeriv v with hp
    have hud : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u x * p x) x := by
      intro x hx
      have hnhds : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
      have h1 := ((hvd x hx).exp).const_mul K
      have h2 := h1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hK)
      exact h2.congr_deriv (by rw [hK x (Ioo_subset_Icc_self hx)]; ring)
    have hwd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
        (fun y => D * (p y * p y) - v y * v y * u y) (-(v x ^ 2 * u x * p x)) x := by
      intro x hx
      have h1 := hveq x hx
      have := ((h1.mul h1).const_mul D).sub (((hvd x hx).mul (hvd x hx)).mul (hud x hx))
      refine this.congr_deriv ?_
      rw [Pi.mul_apply]
      have hDa : D * (u x * v x / D) = u x * v x := mul_div_cancel₀ _ hD.ne'
      linear_combination (2 * p x) * hDa
    have hpm : MonotoneOn p (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hpc
      · rw [interior_Icc]
        intro x hx
        exact (hveq x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hveq x hx).deriv]
        exact div_nonneg (mul_pos (hupos x (Ioo_subset_Icc_self hx))
          (hvpos x (Ioo_subset_Icc_self hx))).le hD.le
    have hWc : ContinuousOn (fun y => D * (p y * p y) - v y * v y * u y) (Icc 0 1) :=
      (continuousOn_const.mul (hpc.mul hpc)).sub ((hvc.mul hvc).mul huc)
    obtain ⟨x0, hx0, hx0'⟩ := exists_hasDerivAt_eq_zero zero_lt_one hvc hv01 hvd
    have hx0J : x0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx0
    have hw0 : D * (p x0 * p x0) - v x0 * v x0 * u x0 ≤ 0 := by
      rw [hx0']
      nlinarith [mul_pos (mul_pos (hvpos x0 hx0J) (hvpos x0 hx0J)) (hupos x0 hx0J)]
    intro x hx
    rcases le_total x x0 with hle | hle
    · have hmono : MonotoneOn (fun y => D * (p y * p y) - v y * v y * u y) (Icc 0 x0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
          (hWc.mono (Icc_subset_Icc le_rfl hx0.2.le))
        · rw [interior_Icc]
          intro y hy
          exact (hwd y ⟨hy.1, hy.2.trans hx0.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y hy
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx0.2⟩
          rw [(hwd y hyI).deriv]
          have hpy : p y ≤ 0 := by
            rw [← hx0']; exact hpm (Ioo_subset_Icc_self hyI) hx0J hy.2.le
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (v y)) (hupos y (Ioo_subset_Icc_self hyI)).le)
            (neg_nonneg.mpr hpy)]
      have hw : D * (p x * p x) - v x * v x * u x ≤ D * (p x0 * p x0) - v x0 * v x0 * u x0 :=
        hmono ⟨hx.1, hle⟩ ⟨hx0.1.le, le_rfl⟩ hle
      nlinarith
    · have hanti : AntitoneOn (fun y => D * (p y * p y) - v y * v y * u y) (Icc x0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x0 1)
          (hWc.mono (Icc_subset_Icc hx0.1.le le_rfl))
        · rw [interior_Icc]
          intro y hy
          exact (hwd y ⟨hx0.1.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y hy
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hx0.1.trans hy.1, hy.2⟩
          rw [(hwd y hyI).deriv]
          have hpy : 0 ≤ p y := by
            rw [← hx0']; exact hpm hx0J (Ioo_subset_Icc_self hyI) hy.1.le
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (v y)) (hupos y (Ioo_subset_Icc_self hyI)).le)
            hpy]
      have hw : D * (p x * p x) - v x * v x * u x ≤ D * (p x0 * p x0) - v x0 * v x0 * u x0 :=
        hanti ⟨le_rfl, hx0.2.le⟩ ⟨hle, hx.2⟩ hle
      nlinarith
