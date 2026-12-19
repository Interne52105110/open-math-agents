import OMAStatements.S_mo_228645
import Mathlib

/-!
The circle `wave c a b` has velocity `velocity a b`, so the fundamental theorem of
calculus gives the integral condition, and an inner product computation gives
`‖wave‖ = 1` on the domain. The map `(c,a,b) ↦ harmonic c a b` is linear on a
finite-dimensional space, hence a continuous linear map, so `circle` is smooth where
`x ≠ y`. Evaluating at times `0`, `1/2`, `1/4` recovers `x`, `y` and `v`, which gives
a smooth left inverse on `{z | z(0) ≠ z(1/2)}`, the embedding property, and the
bijection onto the critical set (there `y = -x`).
-/

open scoped ContDiff InnerProductSpace in
open MeasureTheory Set in
open OMA.S_mo_228645 (wave velocity domain freeLoops critical halfDiff circle) in
theorem OMA.solution : type_of% @OMA.S_mo_228645.main := by
  intro n _
  obtain ⟨th, hth⟩ : ∃ s : unitInterval, (s : ℝ) = 1 / 2 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ s : unitInterval, (s : ℝ) = 1 / 4 :=
    ⟨⟨1 / 4, by norm_num, by norm_num⟩, rfl⟩
  -- values of the circle at special times
  have hw0 : ∀ c a b : OMA.S_mo_228645.E n, (OMA.S_mo_228645.harmonic c a b).1 0 = c + a := by
    intro c a b
    show wave c a b 0 = c + a
    unfold wave OMA.S_mo_228645.angle
    rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hwh : ∀ c a b : OMA.S_mo_228645.E n, (OMA.S_mo_228645.harmonic c a b).1 th = c - a := by
    intro c a b
    show wave c a b th = c - a
    rw [hth]
    unfold wave OMA.S_mo_228645.angle
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    module
  have hwq : ∀ c a b : OMA.S_mo_228645.E n, (OMA.S_mo_228645.harmonic c a b).1 tq = c + b := by
    intro c a b
    show wave c a b tq = c + b
    rw [htq]
    unfold wave OMA.S_mo_228645.angle
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    module
  have hper : ∀ c a b : OMA.S_mo_228645.E n,
      (OMA.S_mo_228645.harmonic c a b).1 0 = (OMA.S_mo_228645.harmonic c a b).1 1 := by
    intro c a b
    show wave c a b 0 = wave c a b 1
    unfold wave OMA.S_mo_228645.angle
    rw [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi]
  -- calculus
  have hvc : ∀ a b : OMA.S_mo_228645.E n, Continuous (velocity a b) := by
    intro a b
    unfold velocity OMA.S_mo_228645.angle
    fun_prop
  have hder : ∀ (c a b : OMA.S_mo_228645.E n) (x : ℝ),
      HasDerivAt (wave c a b) (velocity a b x) x := by
    intro c a b x
    have h1 := (hasDerivAt_id' x).const_mul (2 * Real.pi)
    refine (((h1.cos.smul_const a).const_add c).add (h1.sin.smul_const b)).congr_deriv ?_
    unfold velocity OMA.S_mo_228645.angle
    module
  have key : ∀ (g : ℝ → OMA.S_mo_228645.E n) (t : unitInterval),
      ∫ u in {u : unitInterval | (u : ℝ) ∈ Ioc 0 (t : ℝ)}, g u = ∫ x in (0 : ℝ)..t, g x := by
    intro g t
    have hT : MeasurableSet (Ioc (0 : ℝ) t) := measurableSet_Ioc
    have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 1 := fun x hx => ⟨hx.1.le, hx.2.trans t.2.2⟩
    calc ∫ u in {u : unitInterval | (u : ℝ) ∈ Ioc 0 (t : ℝ)}, g u
        = ∫ u, ((Subtype.val : unitInterval → ℝ) ⁻¹' Ioc 0 t).indicator (fun u => g u) u :=
          (integral_indicator (hT.preimage measurable_subtype_coe)).symm
      _ = ∫ x in Icc (0 : ℝ) 1, (Ioc (0 : ℝ) t).indicator g x :=
          integral_subtype (s := Icc (0 : ℝ) 1) measurableSet_Icc ((Ioc (0 : ℝ) t).indicator g)
      _ = ∫ x in Ioc (0 : ℝ) t, g x := by
          rw [integral_indicator hT, Measure.restrict_restrict hT, inter_eq_left.mpr hsub]
      _ = ∫ x in (0 : ℝ)..t, g x := (intervalIntegral.integral_of_le t.2.1).symm
  have hint : ∀ (c a b : OMA.S_mo_228645.E n) (t : unitInterval),
      (OMA.S_mo_228645.harmonic c a b).1 t - (OMA.S_mo_228645.harmonic c a b).1 0 =
        ∫ u in {u : unitInterval | (u : ℝ) ∈ Ioc 0 (t : ℝ)},
          (OMA.S_mo_228645.harmonic c a b).2 u := by
    intro c a b t
    have hae : ((OMA.S_mo_228645.harmonic c a b).2 : unitInterval → OMA.S_mo_228645.E n)
        =ᵐ[volume] fun u : unitInterval => velocity a b (u : ℝ) :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure unitInterval)) (𝕜 := ℝ) _
    rw [integral_congr_ae (ae_restrict_of_ae hae), key (velocity a b) t,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder c a b x)
        ((hvc a b).intervalIntegrable _ _)]
    rfl
  -- the norm computation
  have hnorm1 : ∀ (c a v : OMA.S_mo_228645.E n) (C S r : ℝ), ⟪c, a⟫_ℝ = 0 → ⟪c, v⟫_ℝ = 0 →
      ⟪a, v⟫_ℝ = 0 → ⟪v, v⟫_ℝ = 1 → ⟪c, c⟫_ℝ + ⟪a, a⟫_ℝ = 1 → r ^ 2 = ⟪a, a⟫_ℝ →
      C ^ 2 + S ^ 2 = 1 → ‖c + C • a + S • (r • v)‖ = 1 := by
    intro c a v C S r h1 h2 h3 h4 h5 h6 h7
    have hw : ⟪c + C • a + S • (r • v), c + C • a + S • (r • v)⟫_ℝ = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm c a, real_inner_comm c v, real_inner_comm a v, h1, h2, h3, h4]
      linear_combination h5 + S ^ 2 * h6 + ⟪a, a⟫_ℝ * h7
    rw [real_inner_self_eq_norm_sq] at hw
    nlinarith [norm_nonneg (c + C • a + S • (r • v))]
  have hmapsFree : MapsTo circle (domain n) (freeLoops n) := by
    rintro p ⟨hx, hv, hy, hxv, hyv⟩
    refine ⟨hper _ _ _, fun t => ?_, fun t => hint _ _ _ t⟩
    show ‖wave (OMA.S_mo_228645.midpoint p.1 p.2.2) (halfDiff p.1 p.2.2)
      (‖halfDiff p.1 p.2.2‖ • p.2.1) t‖ = 1
    unfold wave
    have hX : ⟪p.1, p.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hY : ⟪p.2.2, p.2.2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hcomm : ⟪p.2.2, p.1⟫_ℝ = ⟪p.1, p.2.2⟫_ℝ := real_inner_comm _ _
    have h1 : ⟪OMA.S_mo_228645.midpoint p.1 p.2.2, halfDiff p.1 p.2.2⟫_ℝ = 0 := by
      unfold OMA.S_mo_228645.midpoint halfDiff
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right]
      linear_combination (1 / 4 : ℝ) * hX - (1 / 4 : ℝ) * hY + (1 / 4 : ℝ) * hcomm
    have h2 : ⟪OMA.S_mo_228645.midpoint p.1 p.2.2, p.2.1⟫_ℝ = 0 := by
      unfold OMA.S_mo_228645.midpoint
      simp only [real_inner_smul_left, inner_add_left]
      linear_combination (1 / 2 : ℝ) * hxv + (1 / 2 : ℝ) * hyv
    have h3 : ⟪halfDiff p.1 p.2.2, p.2.1⟫_ℝ = 0 := by
      unfold halfDiff
      simp only [real_inner_smul_left, inner_sub_left]
      linear_combination (1 / 2 : ℝ) * hxv - (1 / 2 : ℝ) * hyv
    have h4 : ⟪p.2.1, p.2.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have h5 : ⟪OMA.S_mo_228645.midpoint p.1 p.2.2, OMA.S_mo_228645.midpoint p.1 p.2.2⟫_ℝ +
        ⟪halfDiff p.1 p.2.2, halfDiff p.1 p.2.2⟫_ℝ = 1 := by
      unfold OMA.S_mo_228645.midpoint halfDiff
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]
      linear_combination (1 / 2 : ℝ) * hX + (1 / 2 : ℝ) * hY
    exact hnorm1 _ _ _ _ _ _ h1 h2 h3 h4 h5 (real_inner_self_eq_norm_sq _).symm
      (Real.cos_sq_add_sin_sq _)
  -- the linear map (c, a, b) ↦ harmonic c a b
  obtain ⟨HL, hHL⟩ : ∃ HL : (OMA.S_mo_228645.E n × OMA.S_mo_228645.E n × OMA.S_mo_228645.E n)
      →L[ℝ] OMA.S_mo_228645.Graph n,
      ∀ c a b, HL (c, a, b) = OMA.S_mo_228645.harmonic c a b := by
    let WL : (OMA.S_mo_228645.E n × OMA.S_mo_228645.E n × OMA.S_mo_228645.E n) →ₗ[ℝ]
        C(unitInterval, OMA.S_mo_228645.E n) :=
      { toFun := fun p => ⟨fun t => wave p.1 p.2.1 p.2.2 t, by
          unfold wave OMA.S_mo_228645.angle; fun_prop⟩
        map_add' := fun p p' => by
          refine ContinuousMap.ext fun t => ?_
          show wave (p + p').1 (p + p').2.1 (p + p').2.2 t =
            wave p.1 p.2.1 p.2.2 t + wave p'.1 p'.2.1 p'.2.2 t
          unfold wave
          simp only [Prod.fst_add, Prod.snd_add]
          module
        map_smul' := fun r p => by
          refine ContinuousMap.ext fun t => ?_
          show wave (r • p).1 (r • p).2.1 (r • p).2.2 t = r • wave p.1 p.2.1 p.2.2 t
          unfold wave
          simp only [Prod.smul_fst, Prod.smul_snd]
          module }
    let VL : (OMA.S_mo_228645.E n × OMA.S_mo_228645.E n × OMA.S_mo_228645.E n) →ₗ[ℝ]
        C(unitInterval, OMA.S_mo_228645.E n) :=
      { toFun := fun p => ⟨fun t => velocity p.2.1 p.2.2 t, by
          unfold velocity OMA.S_mo_228645.angle; fun_prop⟩
        map_add' := fun p p' => by
          refine ContinuousMap.ext fun t => ?_
          show velocity (p + p').2.1 (p + p').2.2 t =
            velocity p.2.1 p.2.2 t + velocity p'.2.1 p'.2.2 t
          unfold velocity
          simp only [Prod.fst_add, Prod.snd_add]
          module
        map_smul' := fun r p => by
          refine ContinuousMap.ext fun t => ?_
          show velocity (r • p).2.1 (r • p).2.2 t = r • velocity p.2.1 p.2.2 t
          unfold velocity
          simp only [Prod.smul_fst, Prod.smul_snd]
          module }
    exact ⟨(⟨WL, WL.continuous_of_finiteDimensional⟩ : _ →L[ℝ] _).prod
      ((ContinuousMap.toLp 2 (volume : Measure unitInterval) ℝ).comp
        ⟨VL, VL.continuous_of_finiteDimensional⟩), fun _ _ _ => rfl⟩
  have hcircHL : ∀ p : OMA.S_mo_228645.Triple n, circle p =
      HL (OMA.S_mo_228645.midpoint p.1 p.2.2, halfDiff p.1 p.2.2,
        ‖halfDiff p.1 p.2.2‖ • p.2.1) := fun p => (hHL _ _ _).symm
  have hcircD : ContDiffOn ℝ ∞ circle {p : OMA.S_mo_228645.Triple n | p.1 ≠ p.2.2} := by
    intro p hp
    have hne : (1 / 2 : ℝ) • (p.1 - p.2.2) ≠ 0 :=
      smul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
    have hM : ContDiffAt ℝ ∞ (fun p : OMA.S_mo_228645.Triple n => (1 / 2 : ℝ) • (p.1 + p.2.2))
        p := ((contDiff_fst.add contDiff_snd.snd).const_smul (1 / 2 : ℝ)).contDiffAt
    have hH : ContDiffAt ℝ ∞ (fun p : OMA.S_mo_228645.Triple n => (1 / 2 : ℝ) • (p.1 - p.2.2))
        p := ((contDiff_fst.sub contDiff_snd.snd).const_smul (1 / 2 : ℝ)).contDiffAt
    have hV : ContDiffAt ℝ ∞ (fun p : OMA.S_mo_228645.Triple n => p.2.1) p :=
      contDiff_snd.fst.contDiffAt
    have hψ := hM.prodMk (hH.prodMk ((hH.norm ℝ hne).smul hV))
    exact (HL.contDiff.contDiffAt.comp p hψ).contDiffWithinAt.congr
      (fun y _ => hcircHL y) (hcircHL p)
  -- the inverse
  obtain ⟨recover, hrec⟩ : ∃ r : OMA.S_mo_228645.Graph n → OMA.S_mo_228645.Triple n, ∀ z,
      r z = (z.1 0, ‖(1 / 2 : ℝ) • (z.1 0 - z.1 th)‖⁻¹ •
        (z.1 tq - (1 / 2 : ℝ) • (z.1 0 + z.1 th)), z.1 th) := ⟨_, fun _ => rfl⟩
  have hev : ∀ t : unitInterval, ContDiff ℝ ∞ (fun z : OMA.S_mo_228645.Graph n => z.1 t) :=
    fun t => ((ContinuousMap.evalCLM ℝ t : C(unitInterval, OMA.S_mo_228645.E n) →L[ℝ] _).comp
      (ContinuousLinearMap.fst ℝ (C(unitInterval, OMA.S_mo_228645.E n))
        (Lp (OMA.S_mo_228645.E n) 2 (volume : Measure unitInterval)))).contDiff
  have hrecD : ContDiffOn ℝ ∞ recover {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th} := by
    intro z hz
    have hne : (1 / 2 : ℝ) • (z.1 0 - z.1 th) ≠ 0 :=
      smul_ne_zero (by norm_num) (sub_ne_zero.mpr hz)
    have hA : ContDiffAt ℝ ∞
        (fun z : OMA.S_mo_228645.Graph n => (1 / 2 : ℝ) • (z.1 0 - z.1 th)) z :=
      (((hev 0).sub (hev th)).const_smul (1 / 2 : ℝ)).contDiffAt
    have hB : ContDiffAt ℝ ∞ (fun z : OMA.S_mo_228645.Graph n =>
        z.1 tq - (1 / 2 : ℝ) • (z.1 0 + z.1 th)) z :=
      ((hev tq).sub (((hev 0).add (hev th)).const_smul (1 / 2 : ℝ))).contDiffAt
    have hC := (hev 0).contDiffAt.prodMk
      ((((hA.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hB).prodMk (hev th).contDiffAt)
    exact hC.contDiffWithinAt.congr (fun y _ => hrec y) (hrec z)
  have hc0 : ∀ p : OMA.S_mo_228645.Triple n, (circle p).1 0 = p.1 := by
    intro p
    unfold circle
    rw [hw0]
    unfold OMA.S_mo_228645.midpoint halfDiff
    module
  have hch : ∀ p : OMA.S_mo_228645.Triple n, (circle p).1 th = p.2.2 := by
    intro p
    unfold circle
    rw [hwh]
    unfold OMA.S_mo_228645.midpoint halfDiff
    module
  have hcq : ∀ p : OMA.S_mo_228645.Triple n, (circle p).1 tq =
      OMA.S_mo_228645.midpoint p.1 p.2.2 + ‖halfDiff p.1 p.2.2‖ • p.2.1 := by
    intro p
    unfold circle
    rw [hwq]
  have hleft : LeftInvOn recover circle (domain n ∩ {p | p.1 ≠ p.2.2}) := by
    rintro p ⟨-, hp⟩
    rw [hrec, hc0, hch, hcq]
    have hr : ‖halfDiff p.1 p.2.2‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (smul_ne_zero (by norm_num) (sub_ne_zero.mpr hp))
    have e : OMA.S_mo_228645.midpoint p.1 p.2.2 + ‖halfDiff p.1 p.2.2‖ • p.2.1 -
        (1 / 2 : ℝ) • (p.1 + p.2.2) = ‖halfDiff p.1 p.2.2‖ • p.2.1 :=
      add_sub_cancel_left _ _
    rw [e]
    exact Prod.ext rfl (Prod.ext (inv_smul_smul₀ hr _) rfl)
  have hmaps : MapsTo circle (domain n ∩ {p | p.1 ≠ p.2.2})
      {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th} := by
    rintro p ⟨-, hp⟩
    show (circle p).1 0 ≠ (circle p).1 th
    rw [hc0, hch]
    exact hp
  have hemb : Topology.IsEmbedding
      (fun p : (domain n ∩ {p | p.1 ≠ p.2.2} : Set (OMA.S_mo_228645.Triple n)) =>
        circle p.val) := by
    have hcont : Continuous
        (fun p : (domain n ∩ {p | p.1 ≠ p.2.2} : Set (OMA.S_mo_228645.Triple n)) =>
          circle p.val) :=
      (hcircD.continuousOn.mono inter_subset_right).comp_continuous continuous_subtype_val
        (fun p => p.2)
    have hF : Continuous
        (fun p : (domain n ∩ {p | p.1 ≠ p.2.2} : Set (OMA.S_mo_228645.Triple n)) =>
          (⟨circle p.val, hmaps p.2⟩ :
            {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th})) :=
      hcont.subtype_mk _
    have hG : Continuous
        (fun z : {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th} => recover z.val) :=
      hrecD.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2)
    have hGF := Topology.IsEmbedding.of_comp hF hG (by
      have hid : ((fun z : {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th} => recover z.val) ∘
          (fun p : (domain n ∩ {p | p.1 ≠ p.2.2} : Set (OMA.S_mo_228645.Triple n)) =>
            (⟨circle p.val, hmaps p.2⟩ :
              {z : OMA.S_mo_228645.Graph n | z.1 0 ≠ z.1 th}))) = Subtype.val :=
        funext fun p => hleft p.2
      rw [hid]
      exact Topology.IsEmbedding.subtypeVal)
    exact Topology.IsEmbedding.subtypeVal.comp hGF
  have hsubU : domain n ∩ circle ⁻¹' critical n ⊆ {p | p.1 ≠ p.2.2} := by
    rintro p ⟨-, x, v, hx, -, -, hcp⟩
    have e0 : p.1 = x := by rw [← hc0 p, hcp, hw0, zero_add]
    have e2 : p.2.2 = -x := by rw [← hch p, hcp, hwh, zero_sub]
    show p.1 ≠ p.2.2
    rw [e0, e2]
    intro hxx
    have hi := congrArg (fun w => ⟪x, w⟫_ℝ) hxx
    simp only [inner_neg_right, real_inner_self_eq_norm_sq, hx] at hi
    norm_num at hi
  have hbij : BijOn circle (domain n ∩ circle ⁻¹' critical n) (critical n) := by
    refine ⟨fun p hp => hp.2, fun p hp p' hp' hpp => ?_, ?_⟩
    · exact (hleft ⟨hp.1, hsubU hp⟩).symm.trans
        ((congrArg recover hpp).trans (hleft ⟨hp'.1, hsubU hp'⟩))
    · rintro z ⟨x, v, hx, hv, hxv, rfl⟩
      have hcirc : circle (x, v, -x) = OMA.S_mo_228645.harmonic 0 x v := by
        show OMA.S_mo_228645.harmonic ((1 / 2 : ℝ) • (x + -x)) ((1 / 2 : ℝ) • (x - -x))
          (‖(1 / 2 : ℝ) • (x - -x)‖ • v) = _
        have e1 : (1 / 2 : ℝ) • (x + -x) = 0 := by rw [add_neg_cancel, smul_zero]
        have e2 : (1 / 2 : ℝ) • (x - -x) = x := by module
        rw [e1, e2, hx, one_smul]
      refine ⟨(x, v, -x), ⟨⟨hx, hv, ?_, hxv, ?_⟩, ⟨x, v, hx, hv, hxv, hcirc⟩⟩, hcirc⟩
      · show ‖-x‖ = 1
        rw [norm_neg, hx]
      · show ⟪-x, v⟫_ℝ = 0
        rw [inner_neg_left, hxv, neg_zero]
  exact ⟨hmapsFree, {p | p.1 ≠ p.2.2}, {z | z.1 0 ≠ z.1 th}, recover,
    isOpen_ne_fun continuous_fst continuous_snd.snd,
    isOpen_ne_fun (hev 0).continuous (hev th).continuous, hsubU, hmaps, hcircD, hrecD, hleft,
    hemb, hbij⟩
