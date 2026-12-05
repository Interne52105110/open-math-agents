import OMAStatements.S_mo_417150
import Mathlib

/-!
Newton's correction `N x = x - f x / f' x` converges quadratically for a `C²` function near a simple
zero `r`: with `m < |f' r|` and `|f'' r| < M`, on a small ball around `r` one has `m < |f'|` and
`|f''| < M`, so `f'` is `M`-Lipschitz there, hence `y ↦ f y - f' x * y` has derivative bounded by
`2 M |x - r|` on the closed ball of radius `|x - r|`, which gives
`|f' x * (x - r) - f x| ≤ 2 M |x - r|²` and `|N x - r| ≤ K |x - r|²` with `K = 2 M / m`.
For `|x - r| < min δ₀ (1 / (2 K))` each step also halves the distance, so three steps give
`|N (N (N x)) - r| ≤ K ^ 7 * |x - r| ^ 8`.
-/

open OMA.S_mo_417150 in
theorem OMA.solution : type_of% @OMA.S_mo_417150.main := by
  intro f r hf hr hd
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiff1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hc1 : Continuous (deriv f) := hdiff1.continuous
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ContDiff.deriv' (n := 1) (by rw [one_add_one_eq_two]; exact hf)
  have hc2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv_one
  obtain ⟨m, hm, hmr⟩ : ∃ m : ℝ, 0 < m ∧ m < |deriv f r| :=
    ⟨|deriv f r| / 2, half_pos (abs_pos.mpr hd), half_lt_self (abs_pos.mpr hd)⟩
  obtain ⟨M, hM, hMr⟩ : ∃ M : ℝ, 0 < M ∧ |deriv (deriv f) r| < M :=
    ⟨|deriv (deriv f) r| + 1, by positivity, lt_add_one _⟩
  have e1 : ∀ᶠ x in nhds r, m < |deriv f x| :=
    (continuous_abs.comp hc1).continuousAt.eventually (lt_mem_nhds hmr)
  have e2 : ∀ᶠ x in nhds r, |deriv (deriv f) x| < M :=
    (continuous_abs.comp hc2).continuousAt.eventually (gt_mem_nhds hMr)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  obtain ⟨K, hK, hKm⟩ : ∃ K : ℝ, 0 < K ∧ K * m = 2 * M :=
    ⟨2 * M / m, div_pos (mul_pos two_pos hM) hm, div_mul_cancel₀ _ hm.ne'⟩
  have hN : ∀ x, |x - r| < δ₀ → |correction f x - r| ≤ K * |x - r| ^ 2 := by
    intro x hx
    have hxb := hball (y := x) (by rw [Real.dist_eq]; exact hx)
    have hlip : ∀ y, |y - r| ≤ |x - r| → |deriv f y - deriv f x| ≤ M * |y - x| := by
      intro y hy
      have hconv : Convex ℝ (Metric.ball r δ₀) := convex_ball r δ₀
      have hxs : x ∈ Metric.ball r δ₀ := by rw [Metric.mem_ball, Real.dist_eq]; exact hx
      have hys : y ∈ Metric.ball r δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hy hx
      have hb : ∀ z ∈ Metric.ball r δ₀, ‖deriv (deriv f) z‖ ≤ M := fun z hz => by
        rw [Real.norm_eq_abs]; exact (hball (Metric.mem_ball.mp hz)).2.le
      have h := hconv.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff1 z) hb hxs hys
      simpa only [Real.norm_eq_abs] using h
    have hD : ∀ z, HasDerivAt (fun y => f y - deriv f x * y) (deriv f z - deriv f x * 1) z :=
      fun z => (hdiff z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv f x))
    have hg : |(f r - deriv f x * r) - (f x - deriv f x * x)| ≤
        (M * (2 * |x - r|)) * |x - r| := by
      have hconv : Convex ℝ (Metric.closedBall r |x - r|) := convex_closedBall r _
      have hxs : x ∈ Metric.closedBall r |x - r| := by
        rw [Metric.mem_closedBall, Real.dist_eq]
      have hrs : r ∈ Metric.closedBall r |x - r| := Metric.mem_closedBall_self (abs_nonneg _)
      have hb : ∀ z ∈ Metric.closedBall r |x - r|,
          ‖deriv (fun y => f y - deriv f x * y) z‖ ≤ M * (2 * |x - r|) := by
        intro z hz
        rw [(hD z).deriv, mul_one, Real.norm_eq_abs]
        have hz' : |z - r| ≤ |x - r| := by rwa [Metric.mem_closedBall, Real.dist_eq] at hz
        have h3 : |z - x| ≤ 2 * |x - r| := by
          have h4 : |z - x| ≤ |z - r| + |x - r| := by
            have h5 := abs_sub (z - r) (x - r)
            rwa [sub_sub_sub_cancel_right] at h5
          linarith
        calc |deriv f z - deriv f x| ≤ M * |z - x| := hlip z hz'
          _ ≤ M * (2 * |x - r|) := mul_le_mul_of_nonneg_left h3 hM.le
      have h := hconv.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hD z).differentiableAt) hb hxs hrs
      simp only [Real.norm_eq_abs] at h
      rw [abs_sub_comm r x] at h
      exact h
    have hmx : m < |deriv f x| := hxb.1
    have hpos : 0 < |deriv f x| := lt_trans hm hmx
    have hne : deriv f x ≠ 0 := abs_pos.mp hpos
    have heq : correction f x - r =
        ((f r - deriv f x * r) - (f x - deriv f x * x)) / deriv f x := by
      unfold correction
      rw [hr]
      field_simp
      ring
    rw [heq, abs_div, div_le_iff₀ hpos]
    have h6 : K * |x - r| ^ 2 * m ≤ K * |x - r| ^ 2 * |deriv f x| :=
      mul_le_mul_of_nonneg_left hmx.le (mul_nonneg hK.le (sq_nonneg _))
    have h7 : K * |x - r| ^ 2 * m = M * (2 * |x - r|) * |x - r| := by
      calc K * |x - r| ^ 2 * m = (K * m) * |x - r| ^ 2 := by ring
        _ = M * (2 * |x - r|) * |x - r| := by rw [hKm]; ring
    linarith
  have hstep : ∀ y, |y - r| < min δ₀ (1 / (2 * K)) →
      |correction f y - r| ≤ K * |y - r| ^ 2 ∧ |correction f y - r| ≤ |y - r| / 2 := by
    intro y hy
    have hy0 : |y - r| < δ₀ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy1 : |y - r| < 1 / (2 * K) := lt_of_lt_of_le hy (min_le_right _ _)
    have h := hN y hy0
    refine ⟨h, h.trans ?_⟩
    have h8 : K * |y - r| ≤ 1 / 2 := by
      have h9 := mul_lt_mul_of_pos_left hy1 hK
      have h10 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
      linarith
    calc K * |y - r| ^ 2 = (K * |y - r|) * |y - r| := by ring
      _ ≤ (1 / 2) * |y - r| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
      _ = |y - r| / 2 := by ring
  refine ⟨K ^ 7, pow_pos hK 7, min δ₀ (1 / (2 * K)),
    lt_min hδ₀ (one_div_pos.mpr (mul_pos two_pos hK)), ?_⟩
  intro x hx
  obtain ⟨h1a, h1b⟩ := hstep x hx
  have hx1 : |correction f x - r| < min δ₀ (1 / (2 * K)) :=
    lt_of_le_of_lt (by linarith [abs_nonneg (x - r)]) hx
  obtain ⟨h2a, h2b⟩ := hstep _ hx1
  have hx2 : |correction f (correction f x) - r| < min δ₀ (1 / (2 * K)) :=
    lt_of_le_of_lt (by linarith [abs_nonneg (correction f x - r)]) hx1
  obtain ⟨h3a, h3b⟩ := hstep _ hx2
  unfold update
  constructor
  · have hA : |correction f x - r| ^ 4 ≤ (K * |x - r| ^ 2) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) h1a 4
    have hB : |correction f (correction f x) - r| ^ 2 ≤ (K * |correction f x - r| ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2a 2
    calc |correction f (correction f (correction f x)) - r|
        ≤ K * |correction f (correction f x) - r| ^ 2 := h3a
      _ ≤ K * (K * |correction f x - r| ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hB hK.le
      _ = K ^ 3 * |correction f x - r| ^ 4 := by ring
      _ ≤ K ^ 3 * (K * |x - r| ^ 2) ^ 4 := mul_le_mul_of_nonneg_left hA (pow_pos hK 3).le
      _ = K ^ 7 * |x - r| ^ 8 := by ring
  · linarith [abs_nonneg (x - r), abs_nonneg (correction f x - r),
      abs_nonneg (correction f (correction f x) - r)]
