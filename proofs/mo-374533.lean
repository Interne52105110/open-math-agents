import OMAStatements.S_mo_374533
import Mathlib

/-!
Oscillation.  Take a smooth bump `v` supported in the closed ball of radius 2 (inside the box)
and, for a large frequency `k`, the two test functions `sin (k v)` and `1 - cos (k v)`.
Both are bounded by 2 and vanish outside the support of `v`, so their sixth-power masses are
bounded by a constant `M0` independent of `k`.  Their Dirichlet energies add up to
`k^2 * energy v` because `cos^2 + sin^2 = 1`, and `energy v > 0`.  So one of the two has energy
at least `|C| * M0 + 1`, whose cube exceeds `C` times the mass.
-/

open MeasureTheory Set in
open scoped ContDiff in
open OMA.S_mo_374533 in
theorem OMA.solution : type_of% @OMA.S_mo_374533.main := by
  intro C
  obtain ⟨v, hv, hvcs, hvts, hv0⟩ : ∃ v : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Metric.closedBall 0 2 ∧ v 0 = 1 := by
    let φ : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    exact ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_eq.subset,
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)⟩
  obtain ⟨w, hwc, hwcs, hw0, hw1⟩ : ∃ w : ℝ × ℝ × ℝ → ℝ, Continuous w ∧ HasCompactSupport w ∧
      (∀ x, 0 ≤ w x) ∧ ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 2, w x = 1 := by
    let ψ : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
    exact ⟨ψ, ψ.continuous, ψ.hasCompactSupport, fun x => ψ.nonneg,
      fun x hx => ψ.one_of_mem_closedBall hx⟩
  have hball : Metric.closedBall (0 : ℝ × ℝ × ℝ) 2 ⊆ box := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have h1 := (norm_fst_le x).trans hx
    have h2 := (norm_snd_le x).trans hx
    have h21 := (norm_fst_le x.2).trans h2
    have h22 := (norm_snd_le x.2).trans h2
    rw [Real.norm_eq_abs, abs_le] at h1 h21 h22
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hgnn : ∀ (u : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ), 0 ≤ gradientSq u x := by
    intro u x
    unfold OMA.S_mo_374533.gradientSq
    positivity
  have hfc : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hgc : Continuous (gradientSq v) :=
    (((hfc.clm_apply continuous_const).pow 2).add ((hfc.clm_apply continuous_const).pow 2)).add
      ((hfc.clm_apply continuous_const).pow 2)
  have hgs : HasCompactSupport (gradientSq v) :=
    (hvcs.fderiv ℝ).comp_left
      (g := fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => (L (1, 0, 0)) ^ 2 + (L (0, 1, 0)) ^ 2 + (L (0, 0, 1)) ^ 2)
      (by simp)
  have hex : ∃ x, gradientSq v x ≠ 0 := by
    by_contra hall
    have hall' : ∀ x, gradientSq v x = 0 := fun x => not_not.mp (fun h => hall ⟨x, h⟩)
    have hfd : ∀ x, fderiv ℝ v x = 0 := by
      intro x
      have h := hall' x
      unfold OMA.S_mo_374533.gradientSq at h
      have h1 : fderiv ℝ v x (1, 0, 0) = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
        linarith [sq_nonneg (fderiv ℝ v x (1, 0, 0)), sq_nonneg (fderiv ℝ v x (0, 1, 0)),
          sq_nonneg (fderiv ℝ v x (0, 0, 1))])
      have h2 : fderiv ℝ v x (0, 1, 0) = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
        linarith [sq_nonneg (fderiv ℝ v x (1, 0, 0)), sq_nonneg (fderiv ℝ v x (0, 1, 0)),
          sq_nonneg (fderiv ℝ v x (0, 0, 1))])
      have h3 : fderiv ℝ v x (0, 0, 1) = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
        linarith [sq_nonneg (fderiv ℝ v x (1, 0, 0)), sq_nonneg (fderiv ℝ v x (0, 1, 0)),
          sq_nonneg (fderiv ℝ v x (0, 0, 1))])
      refine ContinuousLinearMap.ext fun p => ?_
      obtain ⟨a, b, c⟩ := p
      have hdec : ((a, b, c) : ℝ × ℝ × ℝ) =
          a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) +
            c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
        simp
      rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
      simp
    have hconst := is_const_of_fderiv_eq_zero (hv.differentiable (by simp)) hfd 0
      ((5 : ℝ), ((0 : ℝ), (0 : ℝ)))
    have hp : v ((5 : ℝ), ((0 : ℝ), (0 : ℝ))) = 0 := by
      by_contra hne
      have hm := hvts (subset_tsupport v hne)
      rw [mem_closedBall_zero_iff] at hm
      have h6 : ‖(5 : ℝ)‖ ≤ 2 := (norm_fst_le ((5 : ℝ), ((0 : ℝ), (0 : ℝ)))).trans hm
      have h5 : ‖(5 : ℝ)‖ = 5 := by
        rw [Real.norm_eq_abs]
        norm_num
      rw [h5] at h6
      linarith
    linarith
  obtain ⟨x0, hx0⟩ := hex
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∫ x, gradientSq v x := ⟨_, rfl⟩
  have hE : 0 < E := by
    rw [hEdef]
    exact hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero hgs (hgnn v) hx0
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℝ, M0 = ∫ x, 64 * w x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M0 := by
    rw [hM0def]
    exact integral_nonneg (fun x => mul_nonneg (by norm_num) (hw0 x))
  have G : ∀ (Φ Φ' : ℝ → ℝ), ContDiff ℝ ∞ Φ → (∀ t, HasDerivAt Φ (Φ' t) t) → Continuous Φ' →
      Φ 0 = 0 → (∀ t, |Φ t| ≤ 2) →
      TestFunction (fun x => Φ (v x)) ∧ Integrable (gradientSq (fun x => Φ (v x))) ∧
      Integrable (fun x => |Φ (v x)| ^ 6) ∧ massSix (fun x => Φ (v x)) ≤ M0 ∧
      gradientSq (fun x => Φ (v x)) = fun x => Φ' (v x) ^ 2 * gradientSq v x := by
    intro Φ Φ' hΦ hΦd hΦ'c hΦ0 hΦb
    have hu : ContDiff ℝ ∞ (fun x => Φ (v x)) := hΦ.comp hv
    have hucs : HasCompactSupport (fun x => Φ (v x)) := hvcs.comp_left hΦ0
    have hgeq : gradientSq (fun x => Φ (v x)) = fun x => Φ' (v x) ^ 2 * gradientSq v x := by
      funext x
      have hd : HasFDerivAt (fun x => Φ (v x)) (Φ' (v x) • fderiv ℝ v x) x :=
        (hΦd (v x)).comp_hasFDerivAt x (hv.differentiable (by simp) x).hasFDerivAt
      unfold OMA.S_mo_374533.gradientSq
      rw [hd.fderiv]
      show (Φ' (v x) * fderiv ℝ v x (1, 0, 0)) ^ 2 + (Φ' (v x) * fderiv ℝ v x (0, 1, 0)) ^ 2 +
          (Φ' (v x) * fderiv ℝ v x (0, 0, 1)) ^ 2 =
        Φ' (v x) ^ 2 * ((fderiv ℝ v x (1, 0, 0)) ^ 2 + (fderiv ℝ v x (0, 1, 0)) ^ 2 +
          (fderiv ℝ v x (0, 0, 1)) ^ 2)
      ring
    have hts : tsupport (fun x => Φ (v x)) ⊆ box :=
      (closure_mono (Function.support_comp_subset hΦ0 v)).trans (hvts.trans hball)
    have hT : TestFunction (fun x => Φ (v x)) :=
      (⟨hu, hucs, hts⟩ : ContDiff ℝ ∞ (fun x => Φ (v x)) ∧ HasCompactSupport (fun x => Φ (v x)) ∧
        tsupport (fun x => Φ (v x)) ⊆ box)
    have hcs2 : HasCompactSupport (fun x => Φ' (v x) ^ 2 * gradientSq v x) :=
      HasCompactSupport.mul_left (f := fun x => Φ' (v x) ^ 2) hgs
    have hint1 : Integrable (fun x => Φ' (v x) ^ 2 * gradientSq v x) :=
      (((hΦ'c.comp hv.continuous).pow 2).mul hgc).integrable_of_hasCompactSupport hcs2
    have hcs3 : HasCompactSupport (fun x => |Φ (v x)| ^ 6) :=
      hucs.comp_left (g := fun t : ℝ => |t| ^ 6) (by simp)
    have hint2 : Integrable (fun x => |Φ (v x)| ^ 6) :=
      ((continuous_abs.comp hu.continuous).pow 6).integrable_of_hasCompactSupport hcs3
    have hint3 : Integrable (fun x => 64 * w x) :=
      (hwc.integrable_of_hasCompactSupport hwcs).const_mul 64
    have hmass : massSix (fun x => Φ (v x)) ≤ M0 := by
      rw [hM0def]
      show (∫ x, |Φ (v x)| ^ 6) ≤ ∫ x, 64 * w x
      refine integral_mono hint2 hint3 (fun x => ?_)
      show |Φ (v x)| ^ 6 ≤ 64 * w x
      by_cases hx : v x = 0
      · have h0 : |Φ 0| ^ 6 = 0 := by
          rw [hΦ0]
          norm_num
        rw [hx, h0]
        exact mul_nonneg (by norm_num) (hw0 x)
      · have hxm : x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 2 := hvts (subset_tsupport v hx)
        rw [hw1 x hxm, mul_one]
        calc |Φ (v x)| ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (abs_nonneg _) (hΦb (v x)) 6
          _ = 64 := by norm_num
    refine ⟨hT, ?_, hint2, hmass, hgeq⟩
    rw [hgeq]
    exact hint1
  have F : ∀ u : ℝ × ℝ × ℝ → ℝ, massSix u ≤ M0 → |C| * M0 + 1 ≤ energy u →
      C * massSix u < energy u ^ 3 := by
    intro u hm he
    have hm0 : 0 ≤ massSix u := integral_nonneg (fun x => pow_nonneg (abs_nonneg (u x)) 6)
    have a1 : C * massSix u ≤ |C| * M0 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hm0).trans
        (mul_le_mul_of_nonneg_left hm (abs_nonneg C))
    have hT1 : 1 ≤ |C| * M0 + 1 := by
      have := mul_nonneg (abs_nonneg C) hM0
      linarith
    have a2 : |C| * M0 + 1 ≤ (|C| * M0 + 1) ^ 3 := le_self_pow₀ hT1 (by norm_num)
    have a3 : (|C| * M0 + 1) ^ 3 ≤ energy u ^ 3 := pow_le_pow_left₀ (by linarith) he 3
    linarith
  obtain ⟨k, hk1, hkE⟩ : ∃ k : ℝ, 1 ≤ k ∧ 2 * (|C| * M0 + 1) ≤ k * E := by
    have hT : 0 ≤ 2 * (|C| * M0 + 1) := by
      have := mul_nonneg (abs_nonneg C) hM0
      linarith
    refine ⟨2 * (|C| * M0 + 1) / E + 1, ?_, ?_⟩
    · have := div_nonneg hT hE.le
      linarith
    · rw [add_mul, div_mul_cancel₀ _ hE.ne']
      linarith
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := G (fun t => Real.sin (k * t))
    (fun t => Real.cos (k * t) * (k * 1))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    (fun t => ((hasDerivAt_id t).const_mul k).sin) (by fun_prop) (by simp)
    (fun t => (Real.abs_sin_le_one _).trans (by norm_num))
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := G (fun t => 1 - Real.cos (k * t))
    (fun t => -(-Real.sin (k * t) * (k * 1)))
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (fun t => (((hasDerivAt_id t).const_mul k).cos).const_sub 1) (by fun_prop) (by simp)
    (fun t => abs_le.mpr ⟨by linarith [Real.cos_le_one (k * t)],
      by linarith [Real.neg_one_le_cos (k * t)]⟩)
  have es : energy (fun x => Real.sin (k * v x)) =
      ∫ x, (Real.cos (k * v x) * (k * 1)) ^ 2 * gradientSq v x := by
    unfold OMA.S_mo_374533.energy
    rw [hs5]
  have ec : energy (fun x => 1 - Real.cos (k * v x)) =
      ∫ x, (-(-Real.sin (k * v x) * (k * 1))) ^ 2 * gradientSq v x := by
    unfold OMA.S_mo_374533.energy
    rw [hc5]
  have hs2' : Integrable (fun x => (Real.cos (k * v x) * (k * 1)) ^ 2 * gradientSq v x) := by
    have h := hs2
    rw [hs5] at h
    exact h
  have hc2' : Integrable (fun x => (-(-Real.sin (k * v x) * (k * 1))) ^ 2 * gradientSq v x) := by
    have h := hc2
    rw [hc5] at h
    exact h
  have hsum : energy (fun x => Real.sin (k * v x)) + energy (fun x => 1 - Real.cos (k * v x)) =
      k ^ 2 * E := by
    rw [es, ec, ← integral_add hs2' hc2', hEdef, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (Real.cos (k * v x) * (k * 1)) ^ 2 * gradientSq v x +
        (-(-Real.sin (k * v x) * (k * 1))) ^ 2 * gradientSq v x = k ^ 2 * gradientSq v x
    linear_combination (k ^ 2 * gradientSq v x) * (Real.sin_sq_add_cos_sq (k * v x))
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hkk : k * E ≤ k ^ 2 * E := mul_le_mul_of_nonneg_right hk2 hE.le
  rcases le_or_gt (|C| * M0 + 1) (energy (fun x => Real.sin (k * v x))) with h | h
  · exact ⟨fun x => Real.sin (k * v x), hs1, hs2, hs3, F (fun x => Real.sin (k * v x)) hs4 h⟩
  · exact ⟨fun x => 1 - Real.cos (k * v x), hc1, hc2, hc3,
      F (fun x => 1 - Real.cos (k * v x)) hc4 (by linarith)⟩
