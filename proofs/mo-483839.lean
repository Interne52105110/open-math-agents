import OMAStatements.S_mo_483839

/-!
Yes, such a function exists.

Let `s₀(t) = e^{-4|t|} - e^{-8+4|t|}` on `[-1, 1]` and `0` outside (continuous, even, `≥ 0`),
`s(t) = s₀(t) - (s₀(t - 10) + s₀(t + 10)) / 50` and `F(t) = s(t) (1 - i t)`.
Then `F(t) (1 + i t) = s(t) (1 + t²)` is real.

* With `a = e^{-4}` and `D(u) = 1 + a² - 2a cos u`, explicit integration gives
  `∫ s₀(τ) e^{iuτ} dτ = A₀(u) = 8 D(u) / (16 + u²)` and
  `∫ τ s₀(τ) e^{iuτ} dτ = i B₀(u)`, `B₀ = 16 u D / (16 + u²)² - 16 a sin u / (16 + u²)`
  (`S0_closed`, `S1_closed`). Since `a ≤ 1/50`, `|B₀| ≤ (3/10) A₀` (`B0_bound`).
* Translating the three bumps (`master`), the transform of `F` at `u` is
  `(1 - cos(10u)/25) (A₀ + B₀) - (2/5) sin(10u) A₀ ≥ (24/25)(7/10) A₀ - (2/5) A₀ ≥ 0`
  (`F_transform`, `Qr_nonneg`), so `F` is nice.
* The transform of `F(t)(1 + it) = s(t)(1 + t²)` at `u = 0` is
  `∫ s₀(τ) ((24/25)(1 + τ²) - 4) dτ ≤ -(52/25) ∫ s₀ < 0` (`G_integral_neg`): the two far bumps
  are small but are weighted by `1 + t² ≈ 100`. So `F(t)(1 + it)` is not nice.
-/

open MeasureTheory

namespace MO483839

/-- The basic bump `e^{-4|t|} - e^{-8+4|t|}` on `[-1, 1]`, zero outside. -/
noncomputable def s0 (t : ℝ) : ℝ := max 0 (Real.exp (-4 * |t|) - Real.exp (-8 + 4 * |t|))

theorem s0_continuous : Continuous s0 := by
  unfold s0
  fun_prop

theorem s0_nonneg (t : ℝ) : 0 ≤ s0 t := le_max_left _ _

theorem s0_even (t : ℝ) : s0 (-t) = s0 t := by simp [s0]

theorem s0_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : s0 t = 0 := by
  apply max_eq_left
  rw [sub_nonpos]
  apply Real.exp_le_exp.mpr
  linarith

theorem s0_eq {t : ℝ} (ht : |t| ≤ 1) :
    s0 t = Real.exp (-4 * |t|) - Real.exp (-8 + 4 * |t|) := by
  apply max_eq_right
  rw [sub_nonneg]
  apply Real.exp_le_exp.mpr
  linarith

theorem s0_le_one (t : ℝ) : s0 t ≤ 1 := by
  apply max_le zero_le_one
  have h1 : Real.exp (-4 * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
  have h2 := Real.exp_pos (-8 + 4 * |t|)
  linarith

theorem s0_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) : s0 t = 0 := by
  apply s0_eq_zero
  rw [Set.mem_Icc, not_and_or] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

theorem integrable_s0_mul {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun t => (s0 t : ℂ) * g t) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp s0_continuous).mul hg
  · exact HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (fun t ht => by
      simp [s0_eq_zero_of_notMem ht])

theorem integrable_shift {g : ℝ → ℂ} (hg : Continuous g) (a : ℝ) :
    Integrable (fun t => (s0 (t - a) : ℂ) * g t) := by
  have h := (integrable_s0_mul (g := fun τ => g (τ + a)) (by fun_prop)).comp_sub_right a
  simpa using h

theorem shift_integral (g : ℝ → ℂ) (a : ℝ) :
    ∫ t, (s0 (t - a) : ℂ) * g t = ∫ τ, (s0 τ : ℂ) * g (τ + a) := by
  have h := integral_add_right_eq_self (μ := volume) (fun t => (s0 (t - a) : ℂ) * g t) a
  simp only [add_sub_cancel_right] at h
  exact h.symm

/-- The function `s`: a central bump minus two small far bumps. -/
noncomputable def s (t : ℝ) : ℝ := s0 t - 1 / 50 * (s0 (t - 10) + s0 (t + 10))

theorem s_continuous : Continuous s := by
  unfold s
  have := s0_continuous
  fun_prop

theorem s_eq_zero {t : ℝ} (ht : t ∉ Set.Icc (-11 : ℝ) 11) : s t = 0 := by
  rw [Set.mem_Icc, not_and_or] at ht
  have h1 : s0 t = 0 := s0_eq_zero_of_notMem (by
    rw [Set.mem_Icc, not_and_or]
    rcases ht with h | h
    · left; linarith
    · right; linarith)
  have h2 : s0 (t - 10) = 0 := s0_eq_zero_of_notMem (by
    rw [Set.mem_Icc, not_and_or]
    rcases ht with h | h
    · left; linarith
    · right; linarith)
  have h3 : s0 (t + 10) = 0 := s0_eq_zero_of_notMem (by
    rw [Set.mem_Icc, not_and_or]
    rcases ht with h | h
    · left; linarith
    · right; linarith)
  simp [s, h1, h2, h3]

/-- Integrals against `s` reduce to integrals against the basic bump. -/
theorem master {w : ℝ → ℂ} (hw : Continuous w) :
    ∫ t, (s t : ℂ) * w t
      = ∫ τ, (s0 τ : ℂ) * (w τ - 1 / 50 * (w (τ + 10) + w (τ + -10))) := by
  have e1 : ∀ t, (s t : ℂ) * w t = (s0 t : ℂ) * w t
      - 1 / 50 * ((s0 (t - 10) : ℂ) * w t + (s0 (t - -10) : ℂ) * w t) := by
    intro t
    simp only [s, sub_neg_eq_add]
    push_cast
    ring
  have i0 := integrable_s0_mul hw
  have i1 := integrable_shift hw 10
  have i2 := integrable_shift hw (-10)
  have j1 : Integrable (fun τ => (s0 τ : ℂ) * w (τ + 10)) := integrable_s0_mul (by fun_prop)
  have j2 : Integrable (fun τ => (s0 τ : ℂ) * w (τ + -10)) := integrable_s0_mul (by fun_prop)
  have e2 : ∀ τ, (s0 τ : ℂ) * (w τ - 1 / 50 * (w (τ + 10) + w (τ + -10)))
      = (s0 τ : ℂ) * w τ - 1 / 50 * ((s0 τ : ℂ) * w (τ + 10) + (s0 τ : ℂ) * w (τ + -10)) := by
    intro τ
    ring
  have k1 : Integrable (fun t => (1 / 50 : ℂ) * ((s0 (t - 10) : ℂ) * w t
      + (s0 (t - -10) : ℂ) * w t)) := (i1.add i2).const_mul _
  have k2 : Integrable (fun τ => (1 / 50 : ℂ) * ((s0 τ : ℂ) * w (τ + 10)
      + (s0 τ : ℂ) * w (τ + -10))) := (j1.add j2).const_mul _
  simp_rw [e1, e2]
  rw [integral_sub i0 k1, integral_const_mul, integral_add i1 i2,
    shift_integral w 10, shift_integral w (-10),
    integral_sub i0 k2, integral_const_mul, integral_add j1 j2]

/-! ### Integrals against the basic bump -/

/-- Folding an integral against the even bump onto `[0, 1]`. -/
theorem half {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ τ, (s0 τ : ℂ) * g τ = ∫ τ in (0 : ℝ)..1,
      ((Real.exp (-4 * τ) - Real.exp (-8 + 4 * τ) : ℝ) : ℂ) * (g τ + g (-τ)) := by
  have hc : Continuous (fun τ => (s0 τ : ℂ) * g τ) :=
    (Complex.continuous_ofReal.comp s0_continuous).mul hg
  have hc' : Continuous (fun τ => (s0 τ : ℂ) * g (-τ)) :=
    (Complex.continuous_ofReal.comp s0_continuous).mul (hg.comp continuous_neg)
  have h1 : ∫ τ, (s0 τ : ℂ) * g τ = ∫ τ in Set.Ioc (-1 : ℝ) 1, (s0 τ : ℂ) * g τ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 : s0 x = 0 := by
      apply s0_eq_zero
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    simp [h0]
  have h2 : ∫ τ in Set.Ioc (-1 : ℝ) 1, (s0 τ : ℂ) * g τ
      = ∫ τ in (-1 : ℝ)..1, (s0 τ : ℂ) * g τ :=
    (intervalIntegral.integral_of_le (by norm_num)).symm
  have h3 : ∫ τ in (-1 : ℝ)..1, (s0 τ : ℂ) * g τ
      = (∫ τ in (-1 : ℝ)..0, (s0 τ : ℂ) * g τ) + ∫ τ in (0 : ℝ)..1, (s0 τ : ℂ) * g τ :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h4 : ∫ τ in (-1 : ℝ)..0, (s0 τ : ℂ) * g τ = ∫ τ in (0 : ℝ)..1, (s0 τ : ℂ) * g (-τ) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun τ => (s0 τ : ℂ) * g τ)
    simp only [neg_zero, s0_even] at h
    exact h.symm
  rw [h1, h2, h3, h4, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Icc] at hτ
  have habs : |τ| = τ := abs_of_nonneg hτ.1
  have hs : s0 τ = Real.exp (-4 * τ) - Real.exp (-8 + 4 * τ) := by
    have h := s0_eq (t := τ) (by rw [habs]; exact hτ.2)
    rwa [habs] at h
  simp only [hs]
  ring

theorem J0 {c : ℂ} (hc : c ≠ 0) :
    ∫ τ in (0 : ℝ)..1, Complex.exp (c * τ) = (Complex.exp c - 1) / c := by
  rw [integral_exp_mul_complex hc]
  simp

theorem J1 {c : ℂ} (hc : c ≠ 0) :
    ∫ τ in (0 : ℝ)..1, (τ : ℂ) * Complex.exp (c * τ)
      = Complex.exp c / c - (Complex.exp c - 1) / c ^ 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => Complex.exp (c * τ) * ((τ : ℂ) / c - 1 / c ^ 2))
        ((x : ℂ) * Complex.exp (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * x) * (c * 1))
        (x : ℂ) :=
      (Complex.hasDerivAt_exp (c * x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul c)
    have h2 : HasDerivAt (fun z : ℂ => z / c - 1 / c ^ 2) (1 / c) (x : ℂ) :=
      ((hasDerivAt_id (x : ℂ)).div_const c).sub_const _
    have h3 : HasDerivAt (fun τ : ℝ => Complex.exp (c * τ) * ((τ : ℂ) / c - 1 / c ^ 2))
        (Complex.exp (c * x) * (c * 1) * ((x : ℂ) / c - 1 / c ^ 2)
          + Complex.exp (c * x) * (1 / c)) x := (h1.mul h2).comp_ofReal
    convert h3 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  field_simp
  ring

theorem pt (v τ : ℝ) :
    ((Real.exp (-4 * τ) - Real.exp (-8 + 4 * τ) : ℝ) : ℂ)
        * Complex.exp ((v * τ : ℝ) * Complex.I)
      = Complex.exp ((-4 + v * Complex.I) * τ)
        - Complex.exp (-8) * Complex.exp ((4 + v * Complex.I) * τ) := by
  push_cast
  rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

theorem c_ne (v : ℝ) : (4 : ℂ) + v * Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num at h'

theorem c_ne' (v : ℝ) : (-4 : ℂ) + v * Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num at h'

/-- `K0 c = ∫₀¹ e^{cτ} dτ`. -/
noncomputable def K0 (c : ℂ) : ℂ := (Complex.exp c - 1) / c

/-- `K1 c = ∫₀¹ τ e^{cτ} dτ`. -/
noncomputable def K1 (c : ℂ) : ℂ := Complex.exp c / c - (Complex.exp c - 1) / c ^ 2

theorem S0_raw (u : ℝ) :
    ∫ τ, (s0 τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I)
      = K0 (-4 + u * Complex.I) - Complex.exp (-8) * K0 (4 + u * Complex.I)
        + (K0 (-4 + (-u : ℝ) * Complex.I) - Complex.exp (-8) * K0 (4 + (-u : ℝ) * Complex.I)) := by
  rw [half (by fun_prop)]
  have e : ∀ τ : ℝ, ((Real.exp (-4 * τ) - Real.exp (-8 + 4 * τ) : ℝ) : ℂ)
      * (Complex.exp ((u * τ : ℝ) * Complex.I) + Complex.exp ((u * -τ : ℝ) * Complex.I))
      = (Complex.exp ((-4 + u * Complex.I) * τ)
          - Complex.exp (-8) * Complex.exp ((4 + u * Complex.I) * τ))
        + (Complex.exp ((-4 + (-u : ℝ) * Complex.I) * τ)
          - Complex.exp (-8) * Complex.exp ((4 + (-u : ℝ) * Complex.I) * τ)) := by
    intro τ
    rw [mul_add, pt u τ, show u * -τ = -u * τ by ring, pt (-u) τ]
  simp_rw [e]
  have i1 : IntervalIntegrable (fun τ : ℝ => Complex.exp ((-4 + u * Complex.I) * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun τ : ℝ => Complex.exp (-8)
      * Complex.exp ((4 + u * Complex.I) * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun τ : ℝ => Complex.exp ((-4 + (-u : ℝ) * Complex.I) * τ))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have i4 : IntervalIntegrable (fun τ : ℝ => Complex.exp (-8)
      * Complex.exp ((4 + (-u : ℝ) * Complex.I) * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (i1.sub i2) (i3.sub i4), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_sub i3 i4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [J0 (c_ne' u), J0 (c_ne u), J0 (c_ne' (-u)), J0 (c_ne (-u))]
  rfl

theorem S1_raw (u : ℝ) :
    ∫ τ, (s0 τ : ℂ) * ((τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I))
      = K1 (-4 + u * Complex.I) - Complex.exp (-8) * K1 (4 + u * Complex.I)
        - (K1 (-4 + (-u : ℝ) * Complex.I) - Complex.exp (-8) * K1 (4 + (-u : ℝ) * Complex.I)) := by
  rw [half (by fun_prop)]
  have e : ∀ τ : ℝ, ((Real.exp (-4 * τ) - Real.exp (-8 + 4 * τ) : ℝ) : ℂ)
      * ((τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I)
        + ((-τ : ℝ) : ℂ) * Complex.exp ((u * -τ : ℝ) * Complex.I))
      = ((τ : ℂ) * Complex.exp ((-4 + u * Complex.I) * τ)
          - Complex.exp (-8) * ((τ : ℂ) * Complex.exp ((4 + u * Complex.I) * τ)))
        - ((τ : ℂ) * Complex.exp ((-4 + (-u : ℝ) * Complex.I) * τ)
          - Complex.exp (-8) * ((τ : ℂ) * Complex.exp ((4 + (-u : ℝ) * Complex.I) * τ))) := by
    intro τ
    have h1 := pt u τ
    have h2 := pt (-u) τ
    rw [show -u * τ = u * -τ by ring] at h2
    rw [Complex.ofReal_neg]
    linear_combination (τ : ℂ) * h1 - (τ : ℂ) * h2
  simp_rw [e]
  have i1 : IntervalIntegrable (fun τ : ℝ => (τ : ℂ) * Complex.exp ((-4 + u * Complex.I) * τ))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun τ : ℝ => Complex.exp (-8)
      * ((τ : ℂ) * Complex.exp ((4 + u * Complex.I) * τ))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun τ : ℝ => (τ : ℂ)
      * Complex.exp ((-4 + (-u : ℝ) * Complex.I) * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i4 : IntervalIntegrable (fun τ : ℝ => Complex.exp (-8)
      * ((τ : ℂ) * Complex.exp ((4 + (-u : ℝ) * Complex.I) * τ))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub (i1.sub i2) (i3.sub i4), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_sub i3 i4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [J1 (c_ne' u), J1 (c_ne u), J1 (c_ne' (-u)), J1 (c_ne (-u))]
  rfl

/-! ### Closed forms -/

theorem S0_alg (a z zb c₁ c₂ : ℂ) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) :
    (a * z - 1) / c₁ - (a * z - a ^ 2) / (-c₂) + ((a * zb - 1) / c₂ - (a * zb - a ^ 2) / (-c₁))
      = (a * (z + zb) - 1 - a ^ 2) * (c₁ + c₂) / (c₁ * c₂) := by
  field_simp
  ring

theorem S1_alg (a z zb c₁ c₂ : ℂ) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) :
    (a * z / c₁ - (a * z - 1) / c₁ ^ 2) - (a * z / (-c₂) - (a * z - a ^ 2) / (-c₂) ^ 2)
        - ((a * zb / c₂ - (a * zb - 1) / c₂ ^ 2) - (a * zb / (-c₁) - (a * zb - a ^ 2) / (-c₁) ^ 2))
      = (c₁ + c₂) / (c₁ * c₂)
        * (a * (z - zb) + (1 + a ^ 2 - a * (z + zb)) * (c₂ - c₁) / (c₁ * c₂)) := by
  field_simp
  ring

theorem exp_form (v : ℝ) :
    Complex.exp (-4 + v * Complex.I) = (Real.exp (-4) : ℂ) * Complex.exp (v * Complex.I) := by
  rw [Complex.exp_add]
  push_cast
  rfl

theorem exp_form' (v : ℝ) :
    Complex.exp (-8) * Complex.exp (4 + v * Complex.I)
      = (Real.exp (-4) : ℂ) * Complex.exp (v * Complex.I) := by
  rw [← Complex.exp_add, show (-8 : ℂ) + (4 + v * Complex.I) = -4 + v * Complex.I by ring,
    exp_form]

theorem exp_eight : Complex.exp (-8) = (Real.exp (-4) : ℂ) ^ 2 := by
  push_cast
  rw [sq, ← Complex.exp_add]
  norm_num

theorem exp_I (u : ℝ) :
    Complex.exp (u * Complex.I) = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I]
  push_cast
  rfl

theorem exp_I_neg (u : ℝ) :
    Complex.exp ((-u : ℝ) * Complex.I) = (Real.cos u : ℂ) - (Real.sin u : ℂ) * Complex.I := by
  rw [exp_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem c_mul (u : ℝ) :
    (-4 + (u : ℂ) * Complex.I) * (-4 + ((-u : ℝ) : ℂ) * Complex.I) = ((16 + u ^ 2 : ℝ) : ℂ) := by
  push_cast
  linear_combination (-(u : ℂ) ^ 2) * Complex.I_sq

/-- `D u = |1 - e^{-4} e^{iu}|²`. -/
noncomputable def D (u : ℝ) : ℝ := 1 + Real.exp (-4) ^ 2 - 2 * Real.exp (-4) * Real.cos u

/-- The cosine transform of the basic bump. -/
noncomputable def A0 (u : ℝ) : ℝ := 8 * D u / (16 + u ^ 2)

/-- Minus the derivative of `A0`. -/
noncomputable def B0 (u : ℝ) : ℝ :=
  16 * u * D u / (16 + u ^ 2) ^ 2 - 16 * Real.exp (-4) * Real.sin u / (16 + u ^ 2)

theorem S0_closed (u : ℝ) :
    ∫ τ, (s0 τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I) = ((A0 u : ℝ) : ℂ) := by
  rw [S0_raw]
  have t1 : K0 (-4 + u * Complex.I) = ((Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) - 1)
      / (-4 + u * Complex.I) := by
    rw [K0, exp_form]
  have t2 : Complex.exp (-8) * K0 (4 + u * Complex.I)
      = ((Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) - (Real.exp (-4) : ℂ) ^ 2)
        / (-(-4 + ((-u : ℝ) : ℂ) * Complex.I)) := by
    rw [K0, ← mul_div_assoc, mul_sub, mul_one, exp_form', exp_eight]
    congr 1
    push_cast
    ring
  have t3 : K0 (-4 + (-u : ℝ) * Complex.I)
      = ((Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I) - 1)
        / (-4 + ((-u : ℝ) : ℂ) * Complex.I) := by
    rw [K0, exp_form]
  have t4 : Complex.exp (-8) * K0 (4 + (-u : ℝ) * Complex.I)
      = ((Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I) - (Real.exp (-4) : ℂ) ^ 2)
        / (-(-4 + (u : ℂ) * Complex.I)) := by
    rw [K0, ← mul_div_assoc, mul_sub, mul_one, exp_form', exp_eight]
    congr 1
    push_cast
    ring
  rw [t1, t2, t3, t4, S0_alg _ _ _ _ _ (c_ne' u) (c_ne' (-u)), c_mul, exp_I, exp_I_neg]
  simp only [A0, D]
  push_cast
  ring

theorem S1_closed (u : ℝ) :
    ∫ τ, (s0 τ : ℂ) * ((τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I))
      = Complex.I * ((B0 u : ℝ) : ℂ) := by
  rw [S1_raw]
  have t1 : K1 (-4 + u * Complex.I)
      = (Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) / (-4 + u * Complex.I)
        - ((Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) - 1) / (-4 + u * Complex.I) ^ 2 := by
    rw [K1, exp_form]
  have t2 : Complex.exp (-8) * K1 (4 + u * Complex.I)
      = (Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) / (-(-4 + ((-u : ℝ) : ℂ) * Complex.I))
        - ((Real.exp (-4) : ℂ) * Complex.exp (u * Complex.I) - (Real.exp (-4) : ℂ) ^ 2)
          / (-(-4 + ((-u : ℝ) : ℂ) * Complex.I)) ^ 2 := by
    rw [K1, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_one, exp_form', exp_eight]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  have t3 : K1 (-4 + (-u : ℝ) * Complex.I)
      = (Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I)
          / (-4 + ((-u : ℝ) : ℂ) * Complex.I)
        - ((Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I) - 1)
          / (-4 + ((-u : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [K1, exp_form]
  have t4 : Complex.exp (-8) * K1 (4 + (-u : ℝ) * Complex.I)
      = (Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I) / (-(-4 + (u : ℂ) * Complex.I))
        - ((Real.exp (-4) : ℂ) * Complex.exp ((-u : ℝ) * Complex.I) - (Real.exp (-4) : ℂ) ^ 2)
          / (-(-4 + (u : ℂ) * Complex.I)) ^ 2 := by
    rw [K1, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_one, exp_form', exp_eight]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [t1, t2, t3, t4, S1_alg _ _ _ _ _ (c_ne' u) (c_ne' (-u)), c_mul, exp_I, exp_I_neg]
  have hw : (16 + (u : ℂ) ^ 2) ≠ 0 := by
    have h : ((16 + u ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (16 + u ^ 2 : ℝ) ≠ 0)
    simpa using h
  simp only [B0, D]
  push_cast
  field_simp
  ring

/-! ### Estimates -/

theorem exp_neg_four_le : Real.exp (-4) ≤ 1 / 50 := by
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (50 : ℝ) ≤ Real.exp 4 := by
    rw [h1]
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2.le 4
    norm_num at h4
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

theorem D_lower (u : ℝ) : (24 / 25 : ℝ) ≤ D u := by
  have ha := exp_neg_four_le
  have ha0 := Real.exp_pos (-4)
  have hc := Real.cos_le_one u
  unfold D
  nlinarith [sq_nonneg (Real.exp (-4)), mul_le_mul_of_nonneg_left hc ha0.le]

theorem A0_nonneg (u : ℝ) : 0 ≤ A0 u := by
  have hD := D_lower u
  unfold A0
  positivity

theorem B0_bound (u : ℝ) : |B0 u| ≤ 3 / 10 * A0 u := by
  have hD := D_lower u
  have ha := exp_neg_four_le
  have ha0 := Real.exp_pos (-4)
  have hw : (0 : ℝ) < 16 + u ^ 2 := by positivity
  have hq : 0 < D u / (16 + u ^ 2) := div_pos (by linarith) hw
  have e1 : 16 * u * D u / (16 + u ^ 2) ^ 2 = (16 * u / (16 + u ^ 2)) * (D u / (16 + u ^ 2)) := by
    field_simp
  have b1 : |16 * u / (16 + u ^ 2)| ≤ 2 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hw]
      nlinarith [sq_nonneg (u + 4)]
    · rw [div_le_iff₀ hw]
      nlinarith [sq_nonneg (u - 4)]
  have b2 : |16 * Real.exp (-4) * Real.sin u / (16 + u ^ 2)| ≤ 2 / 5 * (D u / (16 + u ^ 2)) := by
    have hs := Real.sin_le_one u
    have hs' := Real.neg_one_le_sin u
    rw [← mul_div_assoc, abs_le]
    constructor
    · rw [← neg_div]
      apply div_le_div_of_nonneg_right _ hw.le
      nlinarith
    · apply div_le_div_of_nonneg_right _ hw.le
      nlinarith
  have b3 : |16 * u * D u / (16 + u ^ 2) ^ 2| ≤ 2 * (D u / (16 + u ^ 2)) := by
    rw [e1, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_right b1 hq.le
  have hA : A0 u = 8 * (D u / (16 + u ^ 2)) := by
    unfold A0
    ring
  rw [hA]
  unfold B0
  calc |16 * u * D u / (16 + u ^ 2) ^ 2 - 16 * Real.exp (-4) * Real.sin u / (16 + u ^ 2)|
      ≤ |16 * u * D u / (16 + u ^ 2) ^ 2| + |16 * Real.exp (-4) * Real.sin u / (16 + u ^ 2)| :=
        abs_sub _ _
    _ ≤ 2 * (D u / (16 + u ^ 2)) + 2 / 5 * (D u / (16 + u ^ 2)) := add_le_add b3 b2
    _ = 3 / 10 * (8 * (D u / (16 + u ^ 2))) := by ring

/-- The Fourier transform of `F`. -/
noncomputable def Qr (u : ℝ) : ℝ :=
  (1 - Real.cos (u * 10) / 25) * (A0 u + B0 u) - 2 / 5 * Real.sin (u * 10) * A0 u

theorem Qr_nonneg (u : ℝ) : 0 ≤ Qr u := by
  have hA := A0_nonneg u
  have hB := abs_le.mp (B0_bound u)
  have hc := Real.cos_le_one (u * 10)
  have hs := Real.sin_le_one (u * 10)
  have h1 : (24 / 25 : ℝ) * (7 / 10 * A0 u) ≤ (1 - Real.cos (u * 10) / 25) * (A0 u + B0 u) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h2 : 2 / 5 * Real.sin (u * 10) * A0 u ≤ 2 / 5 * A0 u := by
    have h3 : Real.sin (u * 10) * A0 u ≤ 1 * A0 u := mul_le_mul_of_nonneg_right hs hA
    linarith
  unfold Qr
  linarith

/-! ### The function `F` -/

/-- The counterexample. -/
noncomputable def F (t : ℝ) : ℂ := (s t : ℂ) * (1 - Complex.I * t)

theorem F_continuous : Continuous F := by
  unfold F
  have := s_continuous
  fun_prop

theorem F_compact : HasCompactSupport F :=
  HasCompactSupport.intro (isCompact_Icc (a := (-11 : ℝ)) (b := 11)) (fun t ht => by
    simp [F, s_eq_zero ht])

theorem w_shift (u τ a : ℝ) :
    Complex.exp ((u * (τ + a) : ℝ) * Complex.I)
      = Complex.exp ((u * τ : ℝ) * Complex.I) * Complex.exp ((u * a : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem F_transform (u : ℝ) :
    ∫ t, Complex.exp ((u * t : ℝ) * Complex.I) * F t = ((Qr u : ℝ) : ℂ) := by
  have hw : Continuous (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I)
      * (1 - Complex.I * t)) := by fun_prop
  have e0 : ∀ t : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) * F t
      = (s t : ℂ) * (Complex.exp ((u * t : ℝ) * Complex.I) * (1 - Complex.I * t)) := by
    intro t
    rw [F]
    ring
  simp_rw [e0]
  rw [master hw]
  have e1 : ∀ τ : ℝ, (s0 τ : ℂ) * (Complex.exp ((u * τ : ℝ) * Complex.I) * (1 - Complex.I * τ)
        - 1 / 50 * (Complex.exp ((u * (τ + 10) : ℝ) * Complex.I)
            * (1 - Complex.I * ((τ + 10 : ℝ) : ℂ))
          + Complex.exp ((u * (τ + -10) : ℝ) * Complex.I)
            * (1 - Complex.I * ((τ + -10 : ℝ) : ℂ))))
      = (1 - (Complex.exp ((u * 10 : ℝ) * Complex.I)
            + Complex.exp ((u * -10 : ℝ) * Complex.I)) / 50
          + Complex.I / 5 * (Complex.exp ((u * 10 : ℝ) * Complex.I)
            - Complex.exp ((u * -10 : ℝ) * Complex.I)))
          * ((s0 τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I))
        - (1 - (Complex.exp ((u * 10 : ℝ) * Complex.I)
            + Complex.exp ((u * -10 : ℝ) * Complex.I)) / 50) * Complex.I
          * ((s0 τ : ℂ) * ((τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I))) := by
    intro τ
    rw [w_shift u τ 10, w_shift u τ (-10)]
    push_cast
    ring
  simp_rw [e1]
  have i1 : Integrable (fun τ : ℝ => (s0 τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I)) :=
    integrable_s0_mul (by fun_prop)
  have i2 : Integrable (fun τ : ℝ => (s0 τ : ℂ)
      * ((τ : ℂ) * Complex.exp ((u * τ : ℝ) * Complex.I))) := integrable_s0_mul (by fun_prop)
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    S0_closed, S1_closed, show u * -10 = -(u * 10) by ring, exp_I, exp_I_neg]
  simp only [Qr]
  push_cast
  linear_combination ((2 / 5 : ℂ) * Complex.sin ((u : ℂ) * 10) * (A0 u : ℂ)
    - (1 - Complex.cos ((u : ℂ) * 10) / 25) * (B0 u : ℂ)) * Complex.I_sq

theorem G_integral_neg : ∫ τ, s0 τ * (24 / 25 * (1 + τ ^ 2) - 4) < 0 := by
  have hpos : 0 < ∫ τ, s0 τ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero s0_continuous
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        (fun t ht => s0_eq_zero_of_notMem ht)) s0_nonneg (x := 0)
    have h := s0_eq (t := 0) (by norm_num)
    rw [h]
    have h8 : Real.exp (-8 + 4 * |(0 : ℝ)|) < Real.exp (-4 * |(0 : ℝ)|) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hint0 : Integrable s0 :=
    s0_continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        (fun t ht => s0_eq_zero_of_notMem ht))
  have hint1 : Integrable (fun τ => s0 τ * (24 / 25 * (1 + τ ^ 2) - 4)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have := s0_continuous
      fun_prop
    · exact HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (fun t ht => by
        simp [s0_eq_zero_of_notMem ht])
  have hle : ∫ τ, s0 τ * (24 / 25 * (1 + τ ^ 2) - 4) ≤ ∫ τ, -(52 / 25) * s0 τ := by
    apply integral_mono hint1 (hint0.const_mul _)
    intro τ
    show s0 τ * (24 / 25 * (1 + τ ^ 2) - 4) ≤ -(52 / 25) * s0 τ
    by_cases h : |τ| ≤ 1
    · have h2 : τ ^ 2 ≤ 1 := by
        have h3 := abs_le.mp h
        nlinarith
      nlinarith [s0_nonneg τ]
    · rw [s0_eq_zero (le_of_lt (not_le.mp h))]
      simp
  rw [integral_const_mul] at hle
  linarith

end MO483839

open MO483839 in
theorem OMA.solution : type_of% @OMA.S_mo_483839.main := by
  refine ⟨F, F_continuous, F_compact, fun u => ⟨Qr u, Qr_nonneg u, F_transform u⟩, fun t => ?_, ?_⟩
  · refine ⟨s t * (1 + t ^ 2), ?_⟩
    rw [F]
    push_cast
    linear_combination (-(s t : ℂ) * (t : ℂ) ^ 2) * Complex.I_sq
  · intro hN
    obtain ⟨r, hr0, hr⟩ := hN 0
    have e0 : ∀ t : ℝ, Complex.exp ((0 * t : ℝ) * Complex.I) * (F t * (1 + Complex.I * (t : ℂ)))
        = (s t : ℂ) * ((1 + t ^ 2 : ℝ) : ℂ) := by
      intro t
      rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, F]
      push_cast
      linear_combination (-(s t : ℂ) * (t : ℂ) ^ 2) * Complex.I_sq
    simp_rw [e0] at hr
    rw [master (w := fun t : ℝ => ((1 + t ^ 2 : ℝ) : ℂ)) (by fun_prop)] at hr
    have e1 : ∀ τ : ℝ, (s0 τ : ℂ) * (((1 + τ ^ 2 : ℝ) : ℂ)
        - 1 / 50 * (((1 + (τ + 10) ^ 2 : ℝ) : ℂ) + ((1 + (τ + -10) ^ 2 : ℝ) : ℂ)))
        = ((s0 τ * (24 / 25 * (1 + τ ^ 2) - 4) : ℝ) : ℂ) := by
      intro τ
      push_cast
      ring
    simp_rw [e1] at hr
    rw [integral_complex_ofReal] at hr
    have h := G_integral_neg
    rw [Complex.ofReal_injective hr] at h
    linarith
