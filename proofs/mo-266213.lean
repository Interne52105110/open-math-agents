import OMAStatements.S_mo_266213
import Mathlib

/-!
The double integral factors as (∫ r R R') times (∫ cos cos). For different
angular indices n ≠ n', the angular integral vanishes: an antiderivative is
sin(t α)/(2α) + sin(t β)/(2β) with α = (n - n')/2, β = (n + n')/2, and it vanishes
at 0 and 2π. For the same n and m ≠ m', the Wronskian-type function
F r = r (R_m' R_m'' - R_m R_m'') has derivative (k_m'² - k_m²) r R_m R_m', is
continuous on [0, a] (flux, edge, cont) and vanishes at 0 and a (neumann),
so the radial integral vanishes since k_m² ≠ k_m'².
-/

theorem OMA.solution : type_of% @OMA.S_mo_266213.main := by
  intro a ha N hN B f i j hij
  obtain ⟨n, m⟩ := i
  obtain ⟨n', m'⟩ := j
  have hpull : ∀ (X Y : ℝ → ℝ) (c1 c2 : ℝ),
      (∫ r in 0..a, ∫ t in 0..2 * Real.pi,
        r * (X r * Real.cos (c1 * t)) * (Y r * Real.cos (c2 * t))) =
      (∫ r in 0..a, r * X r * Y r) *
        ∫ t in 0..2 * Real.pi, Real.cos (c1 * t) * Real.cos (c2 * t) := by
    intro X Y c1 c2
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  simp only [f, OMA.S_mo_266213.prodDisk]
  rw [hpull ((B n).R m) ((B n').R m') ((n : ℝ) / 2) ((n' : ℝ) / 2)]
  by_cases hn : n = n'
  · subst hn
    have hm : m ≠ m' := fun h => hij (by rw [h])
    have hk : (B n).k m' ^ 2 - (B n).k m ^ 2 ≠ 0 := by
      have hne : (B n).k m ≠ (B n).k m' := fun h => hm ((B n).inj h)
      exact sub_ne_zero.mpr fun h =>
        hne ((pow_left_inj₀ ((B n).pos m).le ((B n).pos m').le two_ne_zero).mp h.symm)
    have hderivF : ∀ x ∈ Set.Ioo 0 a, HasDerivAt
        (fun r => r * (deriv ((B n).R m) r * (B n).R m' r - (B n).R m r * deriv ((B n).R m') r))
        (((B n).k m' ^ 2 - (B n).k m ^ 2) * (x * (B n).R m x * (B n).R m' x)) x := by
      intro x hx
      have h := (((B n).ode m x hx).mul ((B n).smooth m' x hx).hasDerivAt).sub
        (((B n).smooth m x hx).hasDerivAt.mul ((B n).ode m' x hx))
      refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    have hFcont : ContinuousOn
        (fun r => r * (deriv ((B n).R m) r * (B n).R m' r - (B n).R m r * deriv ((B n).R m') r))
        (Set.Icc 0 a) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · subst h0
        exact (B n).flux m m'
      rcases eq_or_lt_of_le hx.2 with h1 | h1
      · subst h1
        have hca := Set.right_mem_Icc.mpr ha.le
        exact continuousWithinAt_id.mul ((((B n).edge m).mul ((B n).cont m' x hca)).sub
          (((B n).cont m x hca).mul ((B n).edge m')))
      · exact (hderivF x ⟨h0, h1⟩).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable
        (fun x => ((B n).k m' ^ 2 - (B n).k m ^ 2) * (x * (B n).R m x * (B n).R m' x))
        MeasureTheory.volume 0 a :=
      (continuousOn_const.mul ((continuousOn_id.mul ((B n).cont m)).mul
        ((B n).cont m'))).intervalIntegrable_of_Icc ha.le
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hFcont hderivF hint
    rw [intervalIntegral.integral_const_mul] at hI
    simp only [(B n).neumann, zero_mul, mul_zero, sub_self] at hI
    rw [(mul_eq_zero.mp hI).resolve_left hk, zero_mul]
  · have hα : ((n : ℝ) - n') / 2 ≠ 0 := by
      have : (n : ℝ) ≠ n' := Nat.cast_injective.ne hn
      intro h
      apply this
      linarith
    have hβ : ((n : ℝ) + n') / 2 ≠ 0 := by
      have h0 : 0 < n + n' := by omega
      have : (0 : ℝ) < n + n' := by exact_mod_cast h0
      intro h
      linarith
    have hG : ∀ t, HasDerivAt
        (fun t => Real.sin (t * (((n : ℝ) - n') / 2)) / (2 * (((n : ℝ) - n') / 2)) +
          Real.sin (t * (((n : ℝ) + n') / 2)) / (2 * (((n : ℝ) + n') / 2)))
        (Real.cos ((n : ℝ) / 2 * t) * Real.cos ((n' : ℝ) / 2 * t)) t := by
      intro t
      have h := (((hasDerivAt_mul_const (x := t) (((n : ℝ) - n') / 2)).sin).div_const
        (2 * (((n : ℝ) - n') / 2))).add (((hasDerivAt_mul_const (x := t)
          (((n : ℝ) + n') / 2)).sin).div_const (2 * (((n : ℝ) + n') / 2)))
      refine h.congr_deriv ?_
      rw [mul_div_mul_right _ _ hα, mul_div_mul_right _ _ hβ,
        show t * (((n : ℝ) - n') / 2) = (n : ℝ) / 2 * t - (n' : ℝ) / 2 * t by ring,
        show t * (((n : ℝ) + n') / 2) = (n : ℝ) / 2 * t + (n' : ℝ) / 2 * t by ring,
        Real.cos_sub, Real.cos_add]
      ring
    have hcont : Continuous (fun t => Real.cos ((n : ℝ) / 2 * t) * Real.cos ((n' : ℝ) / 2 * t)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
      (hcont.intervalIntegrable _ _)]
    have h1 : Real.sin (2 * Real.pi * (((n : ℝ) - n') / 2)) = 0 := by
      rw [show 2 * Real.pi * (((n : ℝ) - n') / 2) = (((n : ℤ) - n' : ℤ) : ℝ) * Real.pi by
        push_cast
        ring]
      exact Real.sin_int_mul_pi _
    have h2 : Real.sin (2 * Real.pi * (((n : ℝ) + n') / 2)) = 0 := by
      rw [show 2 * Real.pi * (((n : ℝ) + n') / 2) = ((n + n' : ℕ) : ℝ) * Real.pi by
        push_cast
        ring]
      exact Real.sin_nat_mul_pi _
    rw [h1, h2, zero_mul, zero_mul, Real.sin_zero]
    ring
