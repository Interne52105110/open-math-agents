import OMAStatements.S_mo_202357
import Mathlib

/-!
Differentiate under the integral sign (the integrands are jointly C¹, so their partial derivatives
are bounded on compacts), combine the two integrals, use the two closedness relations pointwise to
turn the integrand into the t-derivative of C, and conclude by the fundamental theorem of calculus
together with the periodicity C s r 1 = C s r 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  have K : ∀ (g : ℝ → ℝ → ℝ), ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) → ∀ x₀ : ℝ,
      HasDerivAt (fun z => ∫ t in (0:ℝ)..1, g z t)
        (∫ t in (0:ℝ)..1, deriv (fun z => g z t) x₀) x₀ ∧
      Continuous (fun p : ℝ × ℝ => deriv (fun z => g z p.2) p.1) := by
    intro g hg x₀
    have hGd := hg.differentiable (by norm_num)
    have hDc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) p (1, 0)) :=
      (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hD : ∀ z t, HasDerivAt (fun z => g z t)
        (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (z, t) (1, 0)) z := by
      intro z t
      exact (hGd (z, t)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))
    have hcont : Continuous (fun p : ℝ × ℝ => deriv (fun z => g z p.2) p.1) := by
      have e : (fun p : ℝ × ℝ => deriv (fun z => g z p.2) p.1) =
          fun p => fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) p (1, 0) := by
        funext p
        exact (hD p.1 p.2).deriv
      rw [e]
      exact hDc
    refine ⟨?_, hcont⟩
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hcont.continuousOn
    have hct : ∀ z, Continuous (g z) := fun z =>
      hg.continuous.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := g)
      (F' := fun z t => deriv (fun z => g z t) z) (x₀ := x₀) (bound := fun _ => C)
      (Metric.ball_mem_nhds x₀ one_pos)
      (Filter.Eventually.of_forall fun z => (hct z).aestronglyMeasurable)
      ((hct x₀).intervalIntegrable _ _)
      ((hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · exact h.2
    · refine Filter.Eventually.of_forall fun t ht z hz => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      exact hC (z, t) ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨ht.1.le, ht.2⟩⟩
    · refine Filter.Eventually.of_forall fun t _ z _ => ?_
      exact (hD z t).differentiableAt.hasDerivAt
  intro A B C P Q hA hB hC hP hQ h1 h2 h3 s r
  unfold OMA.S_mo_202357.Reg at hA hB hC hP hQ
  have h1' : ∀ s r t, deriv (C s r) t - OMA.S_mo_202357.ds B s r t
      + OMA.S_mo_202357.dr A s r t = 0 := h1
  have hm1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1, r, p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hm2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (s, p.1, p.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  have g1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 r p.2 - Q p.1 r p.2) :=
    (hB.comp hm1).sub (hQ.comp hm1)
  have g2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => A s p.1 p.2 - P s p.1 p.2) :=
    (hA.comp hm2).sub (hP.comp hm2)
  obtain ⟨K1, c1⟩ := K (fun z t => B z r t - Q z r t) g1 s
  obtain ⟨K2, c2⟩ := K (fun z t => A s z t - P s z t) g2 r
  have e1 : deriv (fun z => ∫ t in (0:ℝ)..1, B z r t - Q z r t) s =
      ∫ t in (0:ℝ)..1, deriv (fun z => B z r t - Q z r t) s := K1.deriv
  have e2 : deriv (fun z => ∫ t in (0:ℝ)..1, A s z t - P s z t) r =
      ∫ t in (0:ℝ)..1, deriv (fun z => A s z t - P s z t) r := K2.deriv
  have ii1 : IntervalIntegrable (fun t => deriv (fun z => B z r t - Q z r t) s)
      MeasureTheory.volume 0 1 :=
    (c1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have ii2 : IntervalIntegrable (fun t => deriv (fun z => A s z t - P s z t) r)
      MeasureTheory.volume 0 1 :=
    (c2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have p1 : ∀ t, deriv (fun z => B z r t - Q z r t) s =
      OMA.S_mo_202357.ds B s r t - OMA.S_mo_202357.ds Q s r t := by
    intro t
    have dB : Differentiable ℝ (fun z => B z r t) :=
      (hB.comp (contDiff_id.prodMk (contDiff_const (c := (r, t))))).differentiable (by norm_num)
    have dQ : Differentiable ℝ (fun z => Q z r t) :=
      (hQ.comp (contDiff_id.prodMk (contDiff_const (c := (r, t))))).differentiable (by norm_num)
    exact deriv_sub (dB s) (dQ s)
  have p2 : ∀ t, deriv (fun z => A s z t - P s z t) r =
      OMA.S_mo_202357.dr A s r t - OMA.S_mo_202357.dr P s r t := by
    intro t
    have dA : Differentiable ℝ (fun z => A s z t) :=
      (hA.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
        (by norm_num)
    have dP : Differentiable ℝ (fun z => P s z t) :=
      (hP.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
        (by norm_num)
    exact deriv_sub (dA r) (dP r)
  have hint : ∫ t in (0:ℝ)..1, (deriv (fun z => B z r t - Q z r t) s -
      deriv (fun z => A s z t - P s z t) r) = ∫ t in (0:ℝ)..1, deriv (C s r) t :=
    intervalIntegral.integral_congr fun t _ => by
      show deriv (fun z => B z r t - Q z r t) s - deriv (fun z => A s z t - P s z t) r =
        deriv (C s r) t
      rw [p1 t, p2 t]
      linarith [h1' s r t, h2 s r t]
  have hCt : ContDiff ℝ 1 (C s r) :=
    hC.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  rw [e1, e2, ← intervalIntegral.integral_sub ii1 ii2, hint,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hCt.differentiable (by norm_num)) t).hasDerivAt)
      ((hCt.continuous_deriv le_rfl).intervalIntegrable _ _), h3 s r, sub_self]
