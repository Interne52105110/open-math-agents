import OMAStatements.S_mo_444307
import Mathlib

/-!
The left end of the half-strip is negative, so the point `(0, 1/2)` lies in the domain.
Take a smooth bump function equal to `1` on a small ball around it and supported in a
slightly larger ball inside the domain. On the small ball all derivatives vanish and the
expression reduces to `γ (γ + 1) / x ^ 2 - α c ^ (-1/β) γ / x`. If it were in `L^p` on
the domain it would be integrable on the small ball (finite measure), hence, by Fubini,
integrable on an interval around `0`; this is impossible since `1 / x` is dominated by it
near `0`.
-/

open Metric in
open OMA.S_mo_444307 in
theorem OMA.solution : type_of% @OMA.S_mo_444307.main := by
  intro α β γ c a hα _ hγ hγ1 _ ha p hp
  have hE : (1 / (α - 1)) * a ^ (1 - α) < 0 :=
    mul_neg_of_neg_of_pos (one_div_neg.mpr (by linarith)) (Real.rpow_pos_of_pos ha _)
  have hgen : ∀ (A B : ℝ), A ≠ 0 →
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) {0}ᶜ) (fun x : ℝ => (x - 0)⁻¹)
        (fun x : ℝ => A / x ^ 2 - B / x) := by
    intro A B hA
    have hK : 0 < |A| := abs_pos.mpr hA
    have hDpos : 0 < 2 * (|B| + 1) := by positivity
    obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (2 * (|B| + 1)) ≤ |A| := by
      refine ⟨min 1 (|A| / (2 * (|B| + 1))), lt_min one_pos (div_pos hK hDpos),
        min_le_left _ _, ?_⟩
      have h := mul_le_mul_of_nonneg_right
        (min_le_right (1 : ℝ) (|A| / (2 * (|B| + 1)))) hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at h
    refine Asymptotics.IsBigO.of_bound (2 / |A|) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hε)] with x hx0 hxε
    have hx : x ≠ 0 := hx0
    have hxa : |x| < ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hxε
      exact hxε
    have hx2 : 0 < x ^ 2 := by positivity
    have e1 : (A / x ^ 2 - B / x) * x ^ 2 = A - B * x := by
      have e2 : B / x * x ^ 2 = B * x := by
        rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hx]
      rw [sub_mul, div_mul_cancel₀ _ hx2.ne', e2]
    have e3 : (x - 0)⁻¹ * x ^ 2 = x := by
      rw [sub_zero, pow_two, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    have k1 : |A| / 2 ≤ |A - B * x| := by
      have h1 : |A| - |B * x| ≤ |A - B * x| := abs_sub_abs_le_abs_sub A (B * x)
      have h2 : |B * x| = |B| * |x| := abs_mul B x
      have h3 : |B| * |x| ≤ |B| * ε := mul_le_mul_of_nonneg_left hxa.le (abs_nonneg B)
      rw [h2] at h1
      linarith
    have l1 : |(x - 0)⁻¹| * x ^ 2 = |x| := by
      calc |(x - 0)⁻¹| * x ^ 2 = |(x - 0)⁻¹| * |x ^ 2| := by rw [abs_of_pos hx2]
        _ = |(x - 0)⁻¹ * x ^ 2| := (abs_mul _ _).symm
        _ = |x| := by rw [e3]
    have l0 : |A / x ^ 2 - B / x| * x ^ 2 = |A - B * x| := by
      calc |A / x ^ 2 - B / x| * x ^ 2 = |A / x ^ 2 - B / x| * |x ^ 2| := by
            rw [abs_of_pos hx2]
        _ = |(A / x ^ 2 - B / x) * x ^ 2| := (abs_mul _ _).symm
        _ = |A - B * x| := by rw [e1]
    have k2 : 1 ≤ 2 / |A| * |A - B * x| := by
      have h5 : 2 / |A| * (|A| / 2) = 1 := by
        rw [div_mul_div_comm, mul_comm 2 (|A|), div_self (mul_pos hK two_pos).ne']
      have h6 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 2 / |A|)
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    show |(x - 0)⁻¹| ≤ 2 / |A| * |A / x ^ 2 - B / x|
    refine le_of_mul_le_mul_right ?_ hx2
    rw [l1, mul_assoc, l0]
    linarith
  have hconst : ∀ (v : ℝ × ℝ → ℝ) (k : ℝ) (z e : ℝ × ℝ),
      Filter.EventuallyEq (nhds z) v (fun _ => k) → fderiv ℝ v z e = 0 := by
    intro v k z e h
    rw [h.fderiv_eq]
    simp
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ 1 / 4 ∧
      2 * ρ ≤ -((1 / (α - 1)) * a ^ (1 - α)) / 2 :=
    ⟨min (1 / 8) (-((1 / (α - 1)) * a ^ (1 - α)) / 4),
      lt_min (by norm_num) (by linarith),
      by linarith [min_le_left (1 / 8 : ℝ) (-((1 / (α - 1)) * a ^ (1 - α)) / 4)],
      by linarith [min_le_right (1 / 8 : ℝ) (-((1 / (α - 1)) * a ^ (1 - α)) / 4)]⟩
  obtain ⟨f, hfin, hfout⟩ : ∃ f : ContDiffBump ((0 : ℝ), (1 / 2 : ℝ)),
      f.rIn = ρ ∧ f.rOut = 2 * ρ :=
    ⟨⟨ρ, 2 * ρ, hρ, by linarith⟩, rfl, rfl⟩
  have hcl : closedBall ((0 : ℝ), (1 / 2 : ℝ)) (2 * ρ) ⊆ modelDomain α a := by
    intro z hz
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hz
    obtain ⟨h1, h2⟩ := hz
    have h1' : |z.1 - 0| ≤ 2 * ρ := h1
    have h2' : |z.2 - 1 / 2| ≤ 2 * ρ := h2
    rw [abs_le] at h1' h2'
    exact ⟨Set.mem_Ioi.mpr (by linarith), Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨⇑f, f.contDiff, f.hasCompactSupport, ?_, ?_⟩
  · rw [f.tsupport_eq, hfout]
    exact hcl
  · have hu1 : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, f z = 1 := fun z hz =>
      f.one_of_mem_closedBall (by rw [hfin]; exact ball_subset_closedBall hz)
    have hev : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ,
        Filter.EventuallyEq (nhds z) (⇑f) (fun _ => (1 : ℝ)) := fun z hz =>
      f.eventuallyEq_one_of_mem_ball (by rw [hfin]; exact hz)
    have hopen : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ,
        ball ((0 : ℝ), (1 / 2 : ℝ)) ρ ∈ nhds z := fun z hz => isOpen_ball.mem_nhds hz
    have hx : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, dx f z = 0 := fun z hz =>
      hconst f 1 z (1, 0) (hev z hz)
    have hy : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, dy f z = 0 := fun z hz =>
      hconst f 1 z (0, 1) (hev z hz)
    have hxx : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, dx (dx f) z = 0 := fun z hz =>
      hconst (dx f) 0 z (1, 0) (Filter.eventually_of_mem (hopen z hz) hx)
    have hyy : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, dy (dy f) z = 0 := fun z hz =>
      hconst (dy f) 0 z (0, 1) (Filter.eventually_of_mem (hopen z hz) hy)
    have hxy : ∀ z ∈ ball ((0 : ℝ), (1 / 2 : ℝ)) ρ, dx (dy f) z = 0 := fun z hz =>
      hconst (dy f) 0 z (1, 0) (Filter.eventually_of_mem (hopen z hz) hy)
    have hEq : Set.EqOn (perturbed α β γ c f)
        (fun z : ℝ × ℝ => γ * (γ + 1) / z.1 ^ 2 - α * c ^ (-1 / β) * γ / z.1)
        (ball ((0 : ℝ), (1 / 2 : ℝ)) ρ) := by
      intro z hz
      show dx (dx f) z + dy (dy f) z
          + ((-2 * γ) / z.1 * dx f z + γ * (γ + 1) / z.1 ^ 2 * f z
            + 2 * α * c ^ (-1 / β)
                * (z.2 / z.1 * dx (dy f) z - γ * z.2 / z.1 ^ 2 * dy f z)
            + α ^ 2 * c ^ (-2 / β) * z.2 ^ 2 / z.1 ^ 2 * dy (dy f) z
            + α * c ^ (-1 / β) * (dx f z / z.1 - γ / z.1 * f z)
            + α * (α + 1) * c ^ (-2 / β) * z.2 / z.1 ^ 2 * dy f z)
        = γ * (γ + 1) / z.1 ^ 2 - α * c ^ (-1 / β) * γ / z.1
      rw [hxx z hz, hyy z hz, hx z hz, hy z hz, hxy z hz, hu1 z hz]
      ring
    have hA : γ * (γ + 1) ≠ 0 := mul_ne_zero hγ (by
      intro h
      apply hγ1
      linarith)
    intro hmem
    have hSD : ball ((0 : ℝ), (1 / 2 : ℝ)) ρ ⊆ modelDomain α a :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcl
    have h1 := hmem.mono_measure (MeasureTheory.Measure.restrict_mono hSD le_rfl)
    have : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.volume.restrict (ball ((0 : ℝ), (1 / 2 : ℝ)) ρ)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact MeasureTheory.measure_ball_lt_top⟩
    have h2 : MeasureTheory.MemLp (perturbed α β γ c f) 1
        (MeasureTheory.volume.restrict (ball ((0 : ℝ), (1 / 2 : ℝ)) ρ)) :=
      h1.mono_exponent hp
    have h3 : MeasureTheory.IntegrableOn (perturbed α β γ c f)
        (ball ((0 : ℝ), (1 / 2 : ℝ)) ρ) MeasureTheory.volume :=
      MeasureTheory.memLp_one_iff_integrable.mp h2
    have h4 := h3.congr_fun hEq measurableSet_ball
    rw [← ball_prod_same, MeasureTheory.IntegrableOn,
      MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      ← MeasureTheory.Measure.prod_restrict] at h4
    have h6 := h4.prod_left_ae
    have : (MeasureTheory.ae (MeasureTheory.volume.restrict (ball (1 / 2 : ℝ) ρ))).NeBot :=
      MeasureTheory.ae_neBot.mpr (by
        rw [Ne, MeasureTheory.Measure.restrict_eq_zero]
        exact (measure_ball_pos MeasureTheory.volume _ hρ).ne')
    obtain ⟨y, hy6⟩ := h6.exists
    have h7 : MeasureTheory.IntegrableOn
        (fun x : ℝ => γ * (γ + 1) / x ^ 2 - α * c ^ (-1 / β) * γ / x)
        (ball (0 : ℝ) ρ) MeasureTheory.volume := hy6
    rw [Real.ball_eq_Ioo] at h7
    have h8 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr h7
    exact not_intervalIntegrable_of_sub_inv_isBigO_punctured
      (hgen (γ * (γ + 1)) (α * c ^ (-1 / β) * γ) hA)
      (by linarith : (0 : ℝ) - ρ < 0 + ρ).ne
      (Set.mem_uIcc_of_le (by linarith) (by linarith)) h8
