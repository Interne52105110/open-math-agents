import OMAStatements.S_mo_69592
import Mathlib

/-!
Haar uniqueness determines the values at primes. The extension can be constant near one.
Average the norm over translates of p times a random integer. Exactly one residue class
contributes a scaled copy of the mean norm. For odd primes the two roots occupy distinct classes.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro f
    let L := (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f
    let P (t r : ℝ) := ∃ (p : ℕ) (_ : Fact p.Prime) (_ : MeasurableSpace ℤ_[p])
        (_ : BorelSpace ℤ_[p]) (μ : Measure ℤ_[p]) (_ : μ.IsAddHaarMeasure)
        (_ : IsProbabilityMeasure μ), t = p ∧ r = ∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ
    refine ⟨fun t => if h : ∃ r, P t r then h.choose else L, ?_, ?_⟩
    · intro p hp m b μ hμ hprob
      have h : ∃ r, P p r := ⟨_, p, hp, m, b, μ, hμ, hprob, rfl, rfl⟩
      simp only [dif_pos h]
      obtain ⟨q, hq, n, c, ν, hν, hpr, e, eq⟩ := h.choose_spec
      have ep : p = q := by exact_mod_cast e
      subst q
      have em : m = n := b.measurable_eq.trans c.measurable_eq.symm
      subst n
      rw [eq, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ ν]
    · apply (tendsto_const_nhds (x := L)).congr'
      filter_upwards [gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
      rw [dif_neg]
      rintro ⟨r, p, hp, m, b, μ, hμ, hprob, rfl, _⟩
      exact ht.not_ge (by exact_mod_cast hp.out.two_le)
  · intro p hp hp2 m b μ hμ hprob
    have hpl : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
    have hpr : (2 : ℝ) < p := by exact_mod_cast hpl
    let I := ∫ x : ℤ_[p], ‖x‖ ∂μ
    let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod
    have hd (x : ℤ_[p]) : π x = 0 ↔ (p : ℤ_[p]) ∣ x := by
      change PadicInt.toZMod x = 0 ↔ _
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
    have hu (x : ℤ_[p]) (h : π x ≠ 0) : ‖x‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one x) (le_of_not_gt fun e =>
        h ((hd x).mpr ((PadicInt.norm_lt_one_iff_dvd x).mp e)))
    let F (i : ZMod p) (y x : ℤ_[p]) := ‖(p : ℤ_[p]) * x + (y - i.val)‖
    have hi (i : ZMod p) : Integrable (Function.uncurry (F i)) (μ.prod μ) := by
      apply Continuous.integrable_of_hasCompactSupport
      · unfold Function.uncurry F
        fun_prop
      · exact HasCompactSupport.of_compactSpace _
    have hav (i : ZMod p) : (∫ y, ∫ x, F i y x ∂μ ∂μ) = I := by
      rw [integral_integral_swap (hi i)]
      have he (x : ℤ_[p]) : (∫ y, F i y x ∂μ) = I := by
        have heq : (fun y => F i y x) = fun y => ‖((p : ℤ_[p]) * x - i.val) + y‖ := by
          funext y
          unfold F
          rw [show (p : ℤ_[p]) * x + (y - i.val) = (p : ℤ_[p]) * x - i.val + y by ring]
        rw [heq]
        exact integral_add_left_eq_self (fun z : ℤ_[p] => ‖z‖) _
      simp_rw [he]
      simp
    have hs (y : ℤ_[p]) : (∑ i : ZMod p, ∫ x, F i y x ∂μ) = p + ((p : ℝ)⁻¹ * I - 1) := by
      have he (i : ZMod p) : (∫ x, F i y x ∂μ) =
          1 + if π y = i then (p : ℝ)⁻¹ * I - 1 else 0 := by
        by_cases e : π y = i
        · rw [if_pos e, show (1 : ℝ) + ((p : ℝ)⁻¹ * I - 1) = (p : ℝ)⁻¹ * I by ring]
          have hz : π (y - i.val) = 0 := by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, e, sub_self]
          obtain ⟨z, hz'⟩ := (hd _).mp hz
          simp only [F, hz', ← mul_add, norm_mul, PadicInt.norm_p]
          rw [integral_const_mul]
          congr 1
          exact integral_add_right_eq_self (fun w : ℤ_[p] => ‖w‖) z
        · rw [if_neg e, add_zero]
          have hc (x : ℤ_[p]) : F i y x = 1 := by
            apply hu
            rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add,
              map_sub, map_natCast, ZMod.natCast_zmod_val]
            exact sub_ne_zero.mpr e
          simp [hc]
      simp_rw [he]
      simp [Finset.sum_add_distrib, ZMod.card]
    have hmean : (p : ℝ) * I = p + ((p : ℝ)⁻¹ * I - 1) := by
      have h := integral_finsetSum (μ := μ) Finset.univ
        (f := fun i y => ∫ x, F i y x ∂μ) (fun i _ => (hi i).integral_prod_left)
      simp_rw [hs, hav] at h
      simpa [ZMod.card] using h.symm
    have htwo : (2 : ZMod p) ≠ 0 := by
      have h := ZMod.val_natCast_of_lt hpl
      norm_num at h
      intro e
      rw [e, ZMod.val_zero] at h
      contradiction
    have hf (x : ℤ_[p]) : ‖x ^ 2 - 1‖ = ‖-1 + x‖ + ‖1 + x‖ - 1 := by
      rw [show x ^ 2 - 1 = (-1 + x) * (1 + x) by ring, norm_mul]
      by_cases e : π (-1 + x) = 0
      · have hn : π (1 + x) ≠ 0 := by
          rw [map_add, map_neg, map_one] at e
          rw [map_add, map_one, show π x = 1 by linear_combination e, one_add_one_eq_two]
          exact htwo
        rw [hu _ hn]
        ring
      rw [hu _ e]
      ring
    have hint (a : ℤ_[p]) : Integrable (fun x => ‖a + x‖) μ :=
      (by fun_prop : Continuous (fun x : ℤ_[p] => ‖a + x‖)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ht (a : ℤ_[p]) : (∫ x, ‖a + x‖ ∂μ) = I :=
      integral_add_left_eq_self (fun z : ℤ_[p] => ‖z‖) a
    simp_rw [hf]
    have hadd : Integrable (fun x : ℤ_[p] => ‖-1 + x‖ + ‖1 + x‖) μ :=
      (hint (-1)).add (hint 1)
    rw [integral_sub hadd (integrable_const (1 : ℝ)),
      integral_add (hint _) (hint _), ht, ht, integral_const, probReal_univ, one_smul]
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hpoly : (p : ℝ) ^ 2 * I = (p : ℝ) ^ 2 + I - p := by
      linear_combination (p : ℝ) * hmean + I * (mul_inv_cancel₀ h0)
    rw [eq_div_iff (by linarith : (p : ℝ) + 1 ≠ 0)]
    apply mul_right_cancel₀ h1
    linear_combination 2 * hpoly
  · have h : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 := by
      fun_prop (disch := norm_num)
    simpa using h.tendsto
  · have he : (∫ x in (-1 : ℝ)..1, |x ^ 2 - 1|) = ∫ x in (-1 : ℝ)..1, 1 - x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      change |x ^ 2 - 1| = 1 - x ^ 2
      rw [abs_of_nonpos (by nlinarith [hx.1, hx.2] : x ^ 2 - 1 ≤ 0)]
      ring
    rw [he, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num [smul_eq_mul]
