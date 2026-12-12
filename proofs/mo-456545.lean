import OMAStatements.S_mo_456545
import Mathlib

/-!
(1) A radius `r > 0` with `μ k / r ^ 2 = λ` equals `√(μ k / λ)`, so the bad radii form a countable
set; its complement is dense, hence meets `(|R|, ∞)`.
(2) With `k = √λ`, the quantities `P = k u cos(kx) - u' sin(kx)` and `Q = k u sin(kx) + u' cos(kx)`
have zero derivative. `u'(0) = 0` gives `Q ≡ 0`; `u'(r) = 0` and `sin(kr) ≠ 0` give `u(r) = 0`, so
`P ≡ 0`; then `k u = cos · P + sin · Q = 0`. A radius with `sin(kr) ≠ 0` is `|R| + 1` or
`|R| + 1 + π / (2k)` (sine and cosine do not vanish together).
-/

theorem OMA.solution : type_of% @OMA.S_mo_456545.main := by
  have hODE : ∀ (k lam : ℝ), 0 < k → k ^ 2 = lam → ∀ r : ℝ, Real.sin (k * r) ≠ 0 →
      ∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) →
        (∀ x, deriv (deriv u) x = -lam * u x) → deriv u 0 = 0 → deriv u r = 0 →
          ∀ x, u x = 0 := by
    intro k lam hk hk2 r hr u hdu hdu2 hode h0 hr0 x
    have hcos : ∀ y, HasDerivAt (fun z => Real.cos (k * z)) (-Real.sin (k * y) * (k * 1)) y :=
      fun y => ((hasDerivAt_id' y).const_mul k).cos
    have hsin : ∀ y, HasDerivAt (fun z => Real.sin (k * z)) (Real.cos (k * y) * (k * 1)) y :=
      fun y => ((hasDerivAt_id' y).const_mul k).sin
    have hu1 : ∀ y, HasDerivAt u (deriv u y) y := fun y => (hdu y).hasDerivAt
    have hu2 : ∀ y, HasDerivAt (deriv u) (-lam * u y) y := by
      intro y
      rw [← hode y]
      exact (hdu2 y).hasDerivAt
    have hP : ∀ y, HasDerivAt
        (fun z => k * u z * Real.cos (k * z) - deriv u z * Real.sin (k * z)) 0 y := by
      intro y
      refine ((((hu1 y).const_mul k).mul (hcos y)).sub ((hu2 y).mul (hsin y))).congr_deriv ?_
      rw [← hk2]
      ring
    have hQ : ∀ y, HasDerivAt
        (fun z => k * u z * Real.sin (k * z) + deriv u z * Real.cos (k * z)) 0 y := by
      intro y
      refine ((((hu1 y).const_mul k).mul (hsin y)).add ((hu2 y).mul (hcos y))).congr_deriv ?_
      rw [← hk2]
      ring
    have hPc : ∀ y, k * u y * Real.cos (k * y) - deriv u y * Real.sin (k * y) =
        k * u 0 * Real.cos (k * 0) - deriv u 0 * Real.sin (k * 0) :=
      fun y => is_const_of_deriv_eq_zero (fun z => (hP z).differentiableAt)
        (fun z => (hP z).deriv) y 0
    have hQc : ∀ y, k * u y * Real.sin (k * y) + deriv u y * Real.cos (k * y) =
        k * u 0 * Real.sin (k * 0) + deriv u 0 * Real.cos (k * 0) :=
      fun y => is_const_of_deriv_eq_zero (fun z => (hQ z).differentiableAt)
        (fun z => (hQ z).deriv) y 0
    have e0 : k * u 0 * Real.cos (k * 0) - deriv u 0 * Real.sin (k * 0) = k * u 0 := by
      rw [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    have f0 : k * u 0 * Real.sin (k * 0) + deriv u 0 * Real.cos (k * 0) = 0 := by
      rw [mul_zero, Real.cos_zero, Real.sin_zero, h0, mul_zero, zero_mul, add_zero]
    have hQr := hQc r
    rw [hr0, zero_mul, add_zero, f0] at hQr
    have hur : u r = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hQr).resolve_right hr)).resolve_left hk.ne'
    have hPr := hPc r
    rw [e0, hr0, zero_mul, sub_zero, hur, mul_zero, zero_mul] at hPr
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hPr.symm).resolve_left hk.ne'
    have h1 := hPc x
    have h2 := hQc x
    rw [e0, hu0, mul_zero] at h1
    rw [f0] at h2
    have hsc := Real.sin_sq_add_cos_sq (k * x)
    have h3 : k * u x = 0 := by
      linear_combination (Real.cos (k * x)) * h1 + (Real.sin (k * x)) * h2 - (k * u x) * hsc
    exact (mul_eq_zero.mp h3).resolve_left hk.ne'
  refine ⟨fun μ lam R hlam => ?_, fun lam R hlam => ?_⟩
  · have hS : {r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam} ⊆
        ⋃ k : ℕ, {Real.sqrt (μ k / lam)} := by
      rintro r ⟨hr, k, hk⟩
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_singleton_iff.mpr ?_⟩
      rw [div_eq_iff (pow_ne_zero 2 hr.ne')] at hk
      rw [hk, mul_div_cancel_left₀ _ hlam.ne', Real.sqrt_sq hr.le]
    have hc : ({r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}).Countable :=
      (Set.countable_iUnion fun k => Set.countable_singleton _).mono hS
    refine ⟨hc, ?_⟩
    obtain ⟨r, hr, hrR⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioi (Set.nonempty_Ioi (a := |R|))
    have hRr : |R| < r := hrR
    refine ⟨r, lt_of_le_of_lt (le_abs_self R) hRr, lt_of_le_of_lt (abs_nonneg R) hRr,
      fun k hk => hr ⟨lt_of_le_of_lt (abs_nonneg R) hRr, k, hk⟩⟩
  · have hk : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hk2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    by_cases hs : Real.sin (Real.sqrt lam * (|R| + 1)) = 0
    · refine ⟨|R| + 1 + Real.pi / (2 * Real.sqrt lam), ?_, ?_, hODE _ lam hk hk2 _ ?_⟩
      · have := le_abs_self R
        have : 0 < Real.pi / (2 * Real.sqrt lam) := by positivity
        linarith
      · positivity
      · have e : Real.sqrt lam * (|R| + 1 + Real.pi / (2 * Real.sqrt lam)) =
            Real.sqrt lam * (|R| + 1) + Real.pi / 2 := by
          rw [mul_add, mul_div_assoc', mul_comm 2 (Real.sqrt lam), mul_div_mul_left _ _ hk.ne']
        rw [e, Real.sin_add_pi_div_two]
        intro hc
        have := Real.sin_sq_add_cos_sq (Real.sqrt lam * (|R| + 1))
        rw [hs, hc] at this
        norm_num at this
    · exact ⟨|R| + 1, by linarith [le_abs_self R], by positivity, hODE _ lam hk hk2 _ hs⟩
