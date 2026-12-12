import OMAStatements.S_mo_377724
import Mathlib

/-!
Along the flow `u' = -u^3`, the quantity `g = u^2 (1 + 2 t x^2) - x^2` satisfies `g' = -2 u^2 g`,
so `g^2` is antitone on `[0, ∞)` and vanishes at `0`; hence `X t x ^ 2 (1 + 2 t x^2) = x^2`.
With the intermediate value theorem the sign of `X t x` is that of `x`, so
`X (1/2) x = x / sqrt (1 + x^2)`. Take `A = [0, 8/sqrt 185]`, `B = -A` (written with squares)
and `l = 1/2`: the Minkowski mean lies in `C = [-4/sqrt 185, 4/sqrt 185]`, whose preimage is
`[-4/13, 4/13]`, while the preimages of `A`, `B` contain `[0, 8/11]` and `[-8/11, 0]`.
Bounding the Gaussian density by `c (1 - x^2/2) ≤ c exp (-x^2/2) ≤ c` gives
`ν A, ν B ≥ c (8/11 - (8/11)^3/6) > c (8/13) ≥ ν C`, contradicting log-concavity.
-/

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_377724.main := by
  intro X hX0 hXd hX0d hLC
  have hdf : ∀ y, deriv OMA.S_mo_377724.f y = y ^ 3 := by
    intro y
    have h1 : HasDerivAt OMA.S_mo_377724.f (y ^ 3) y := by
      have h2 := (((hasDerivAt_id' (x := y)).fun_mul (hasDerivAt_id' (x := y))).fun_mul
        ((hasDerivAt_id' (x := y)).fun_mul (hasDerivAt_id' (x := y)))).div_const 4
      have hfeq : OMA.S_mo_377724.f = fun x => x * x * (x * x) / 4 := by
        funext x
        unfold OMA.S_mo_377724.f
        ring
      rw [hfeq]
      exact h2.congr_deriv (by ring)
    exact h1.deriv
  have hu : ∀ x, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => X s x) (-(X t x) ^ 3) t := by
    intro x t ht
    have := hXd x t ht
    rwa [hdf] at this
  have hcont : ∀ x, ContinuousOn (fun s => X s x) (Set.Ici 0) := by
    intro x t ht
    rcases (Set.mem_Ici.mp ht).eq_or_lt with h | h
    · subst h
      exact (hX0d x).continuousWithinAt
    · exact (hu x t h).continuousAt.continuousWithinAt
  have hrel : ∀ x, ∀ t : ℝ, 0 ≤ t → X t x * X t x * (1 + 2 * t * x ^ 2) = x ^ 2 := by
    intro x
    have hGd : ∀ t : ℝ, 0 < t → HasDerivAt
        (fun s => (X s x * X s x * (1 + 2 * s * x ^ 2) - x ^ 2) *
          (X s x * X s x * (1 + 2 * s * x ^ 2) - x ^ 2))
        (-4 * (X t x) ^ 2 * ((X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2) *
          (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2))) t := by
      intro t ht
      have h2 : HasDerivAt (fun s : ℝ => 1 + 2 * s * x ^ 2) (2 * x ^ 2) t := by
        have := (((hasDerivAt_id' (x := t)).const_mul 2).mul_const (x ^ 2)).const_add 1
        exact this.congr_deriv (by ring)
      have hg := (((hu x t ht).fun_mul (hu x t ht)).fun_mul h2).sub_const (x ^ 2)
      have hG := hg.fun_mul hg
      exact hG.congr_deriv (by ring)
    have hGc : ContinuousOn
        (fun s => (X s x * X s x * (1 + 2 * s * x ^ 2) - x ^ 2) *
          (X s x * X s x * (1 + 2 * s * x ^ 2) - x ^ 2)) (Set.Ici 0) := by
      have hc := hcont x
      fun_prop
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) hGc
      (f' := fun t => -4 * (X t x) ^ 2 * ((X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2) *
          (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2)))
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hGd t ht).hasDerivWithinAt)
      (fun t _ => by
        have := mul_nonneg (sq_nonneg (X t x))
          (mul_self_nonneg (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2))
        linarith)
    intro t ht
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hX0] at h
    have h0 : (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2) *
        (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2) = 0 := by
      have := mul_self_nonneg (X t x * X t x * (1 + 2 * t * x ^ 2) - x ^ 2)
      linarith
    have h1 := mul_self_eq_zero.mp h0
    linarith
  have hv : ∀ x, X (1 / 2) x * X (1 / 2) x * (1 + x ^ 2) = x ^ 2 := by
    intro x
    have := hrel x (1 / 2) (by norm_num)
    linear_combination this
  have hpos : ∀ x : ℝ, 0 < x → 0 < X (1 / 2) x := by
    intro x hx
    by_contra hneg
    rw [not_lt] at hneg
    have hc : ContinuousOn (fun s => X s x) (Set.Icc 0 (1 / 2)) :=
      (hcont x).mono Set.Icc_subset_Ici_self
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun s => X s x) (1 / 2)) ((fun s => X s x) 0) := by
      constructor
      · show X (1 / 2) x ≤ 0
        exact hneg
      · show 0 ≤ X 0 x
        rw [hX0]
        exact hx.le
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hc hmem
    have ht0' : X t x = 0 := ht0
    have := hrel x t ht.1
    rw [ht0'] at this
    have := pow_pos hx 2
    linarith
  have hneg : ∀ x : ℝ, x < 0 → X (1 / 2) x < 0 := by
    intro x hx
    by_contra hneg
    rw [not_lt] at hneg
    have hc : ContinuousOn (fun s => X s x) (Set.Icc 0 (1 / 2)) :=
      (hcont x).mono Set.Icc_subset_Ici_self
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun s => X s x) 0) ((fun s => X s x) (1 / 2)) := by
      constructor
      · show X 0 x ≤ 0
        rw [hX0]
        exact hx.le
      · show 0 ≤ X (1 / 2) x
        exact hneg
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc hmem
    have ht0' : X t x = 0 := ht0
    have := hrel x t ht.1
    rw [ht0'] at this
    have := pow_pos (neg_pos.mpr hx) 2
    linarith
  have hzero : X (1 / 2) 0 = 0 := by
    have h := hv 0
    have h' : X (1 / 2) 0 * X (1 / 2) 0 = 0 := by linarith
    exact mul_self_eq_zero.mp h'
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ X (1 / 2) x := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · subst h
      exact hzero.symm.le
    · exact (hpos x h).le
  have hnp : ∀ x : ℝ, x ≤ 0 → X (1 / 2) x ≤ 0 := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · rw [h]
      exact hzero.le
    · exact (hneg x h).le
  have hform : X (1 / 2) = fun x => x / Real.sqrt (1 + x ^ 2) := by
    funext x
    have hS : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hS2 : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    rw [eq_div_iff hS.ne']
    have key : (X (1 / 2) x * Real.sqrt (1 + x ^ 2) - x) *
        (X (1 / 2) x * Real.sqrt (1 + x ^ 2) + x) = 0 := by
      linear_combination hv x + X (1 / 2) x * X (1 / 2) x * hS2
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · rcases lt_trichotomy x 0 with hx | hx | hx
      · have := mul_neg_of_neg_of_pos (hneg x hx) hS
        linarith
      · subst hx
        linarith
      · have := mul_pos (hpos x hx) hS
        linarith
  have hmeas : Measurable (X (1 / 2)) := by
    rw [hform]
    exact (continuous_id.div (by fun_prop)
      (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')).measurable
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ :=
    ⟨_, rfl⟩
  have hc0 : 0 < c0 := by
    rw [hc0def, NNReal.coe_one, mul_one]
    positivity
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x = c0 * Real.exp (-x ^ 2 / 2) := by
    intro x
    rw [hc0def]
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hlow : ∀ p q : ℝ, p ≤ q → ∀ L : ℝ,
      L ≤ c0 * (q - q * q * q / 6) - c0 * (p - p * p * p / 6) →
      ENNReal.ofReal L ≤ ProbabilityTheory.gaussianReal 0 1 (Set.Icc p q) := by
    intro p q hpq L hL
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
    apply ENNReal.ofReal_le_ofReal
    have hder : ∀ x ∈ Set.uIcc p q,
        HasDerivAt (fun x => c0 * (x - x * x * x / 6)) (c0 * (1 - x ^ 2 / 2)) x := by
      intro x _
      have h1 := ((hasDerivAt_id' (x := x)).sub ((((hasDerivAt_id' (x := x)).fun_mul
        (hasDerivAt_id' (x := x))).fun_mul (hasDerivAt_id' (x := x))).div_const 6)).const_mul c0
      exact h1.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ => c0 * (1 - x ^ 2 / 2)) MeasureTheory.volume p q :=
      (by fun_prop : Continuous fun x : ℝ => c0 * (1 - x ^ 2 / 2)).intervalIntegrable p q
    have hF : ∫ x in p..q, c0 * (1 - x ^ 2 / 2) =
        c0 * (q - q * q * q / 6) - c0 * (p - p * p * p / 6) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => c0 * (x - x * x * x / 6))
        (f' := fun x => c0 * (1 - x ^ 2 / 2)) hder hint
    have hmono := intervalIntegral.integral_mono_on hpq hint
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable (fun x _ => by
        rw [hpdf x]
        show c0 * (1 - x ^ 2 / 2) ≤ c0 * Real.exp (-x ^ 2 / 2)
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x ^ 2 / 2)]) hc0.le)
    linarith
  have hup : ∀ p q : ℝ, p ≤ q →
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc p q) ≤ ENNReal.ofReal (c0 * (q - p)) := by
    intro p q hpq
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
    apply ENNReal.ofReal_le_ofReal
    have hmono := intervalIntegral.integral_mono_on hpq
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
      ((show Continuous fun _ : ℝ => c0 from continuous_const).intervalIntegrable p q)
      (fun x _ => by
        rw [hpdf x]
        show c0 * Real.exp (-x ^ 2 / 2) ≤ c0
        have hx2 : -x ^ 2 / 2 ≤ 0 := by
          have := sq_nonneg x
          linarith
        exact mul_le_of_le_one_right hc0.le (Real.exp_le_one_iff.mpr hx2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  let A : Set ℝ := {y | 0 ≤ y ∧ 185 * y ^ 2 ≤ 64}
  let B : Set ℝ := {y | y ≤ 0 ∧ 185 * y ^ 2 ≤ 64}
  let C : Set ℝ := {y | 185 * y ^ 2 ≤ 16}
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le (f := fun y : ℝ => 185 * y ^ 2) (g := fun _ : ℝ => (64 : ℝ))
        (by fun_prop) measurable_const)
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le (f := fun y : ℝ => 185 * y ^ 2) (g := fun _ : ℝ => (64 : ℝ))
        (by fun_prop) measurable_const)
  have hCm : MeasurableSet C :=
    measurableSet_le (f := fun y : ℝ => 185 * y ^ 2) (g := fun _ : ℝ => (16 : ℝ))
      (by fun_prop) measurable_const
  have hsub : (1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • B ⊆ C := by
    rintro z ⟨p, ⟨a, ⟨ha0, ha1⟩, rfl⟩, q, ⟨b, ⟨hb0, hb1⟩, rfl⟩, rfl⟩
    show 185 * ((1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b) ^ 2 ≤ 16
    rw [smul_eq_mul, smul_eq_mul]
    rcases le_total 0 (a + b) with h | h
    · have : (a + b) ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith
    · have : (a + b) ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
  have hApre : Set.Icc 0 (8 / 11) ⊆ X (1 / 2) ⁻¹' A := by
    rintro x ⟨hx0, hx1⟩
    show 0 ≤ X (1 / 2) x ∧ 185 * X (1 / 2) x ^ 2 ≤ 64
    refine ⟨hnn x hx0, ?_⟩
    have h121 : 121 * x ^ 2 ≤ 64 := by nlinarith
    have h1 := hv x
    nlinarith [(by positivity : (0 : ℝ) < 1 + x ^ 2)]
  have hBpre : Set.Icc (-(8 / 11)) 0 ⊆ X (1 / 2) ⁻¹' B := by
    rintro x ⟨hx0, hx1⟩
    show X (1 / 2) x ≤ 0 ∧ 185 * X (1 / 2) x ^ 2 ≤ 64
    refine ⟨hnp x hx1, ?_⟩
    have h121 : 121 * x ^ 2 ≤ 64 := by nlinarith
    have h1 := hv x
    nlinarith [(by positivity : (0 : ℝ) < 1 + x ^ 2)]
  have hCpre : X (1 / 2) ⁻¹' C ⊆ Set.Icc (-(4 / 13)) (4 / 13) := by
    intro x hx
    have hx' : 185 * X (1 / 2) x ^ 2 ≤ 16 := hx
    have h1 := hv x
    have h2 := mul_le_mul_of_nonneg_right hx' (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)
    have h3 : x ^ 2 ≤ (4 / 13) ^ 2 := by linarith
    exact abs_le_of_sq_le_sq' h3 (by norm_num)
  have hLC' := hLC A B hAm hBm (1 / 2) (by norm_num) (by norm_num)
  rw [MeasureTheory.Measure.map_apply hmeas hAm, MeasureTheory.Measure.map_apply hmeas hBm]
    at hLC'
  have hmid : MeasureTheory.Measure.map (X (1 / 2)) (ProbabilityTheory.gaussianReal 0 1)
      ((1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • B) ≤
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-(4 / 13)) (4 / 13)) := by
    calc _ ≤ MeasureTheory.Measure.map (X (1 / 2)) (ProbabilityTheory.gaussianReal 0 1) C :=
          MeasureTheory.measure_mono hsub
      _ = ProbabilityTheory.gaussianReal 0 1 (X (1 / 2) ⁻¹' C) :=
          MeasureTheory.Measure.map_apply hmeas hCm
      _ ≤ _ := MeasureTheory.measure_mono hCpre
  have hLpos : 0 < c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6) :=
    mul_pos hc0 (by norm_num)
  have hνA : ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ≤
      ProbabilityTheory.gaussianReal 0 1 (X (1 / 2) ⁻¹' A) :=
    (hlow 0 (8 / 11) (by norm_num) _ (le_of_eq (by ring))).trans
      (MeasureTheory.measure_mono hApre)
  have hνB : ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ≤
      ProbabilityTheory.gaussianReal 0 1 (X (1 / 2) ⁻¹' B) :=
    (hlow (-(8 / 11)) 0 (by norm_num) _ (le_of_eq (by ring))).trans
      (MeasureTheory.measure_mono hBpre)
  have hL0 : ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hLpos).ne'
  have hprod : ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ≤
      ProbabilityTheory.gaussianReal 0 1 (X (1 / 2) ⁻¹' A) ^ (1 / 2 : ℝ) *
        ProbabilityTheory.gaussianReal 0 1 (X (1 / 2) ⁻¹' B) ^ (1 - 1 / 2 : ℝ) := by
    calc ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6))
        = ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (c0 * (8 / 11 - 8 / 11 * (8 / 11) * (8 / 11) / 6)) ^
            (1 - 1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_add _ _ hL0 ENNReal.ofReal_ne_top]
          norm_num
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hνA (by norm_num))
          (ENNReal.rpow_le_rpow hνB (by norm_num))
  have hfin := (hprod.trans hLC').trans (hmid.trans (hup (-(4 / 13)) (4 / 13) (by norm_num)))
  have hU0 : 0 ≤ c0 * (4 / 13 - -(4 / 13)) := mul_nonneg hc0.le (by norm_num)
  have := (ENNReal.ofReal_le_ofReal_iff hU0).mp hfin
  linarith
