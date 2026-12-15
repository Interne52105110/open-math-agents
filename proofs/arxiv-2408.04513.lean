import OMAStatements.S_arxiv_2408_04513
import Mathlib

/-!
In dimension one the constant unit field on a ball has zero weak divergence.
Every smooth compactly supported convolution of a global extension would have
zero derivative and be integrable, hence vanish. Testing at the origin then
forces the extension to vanish almost everywhere.
-/

open MeasureTheory Set OMA.S_arxiv_2408_04513 in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_04513.main) := by
  intro H
  let X := Space 1
  let s := Metric.ball (0 : X) 1
  have hs : s.Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨E, he, hd⟩ := H 1 one_pos s hs Metric.isOpen_ball Metric.isBounded_ball
    (convex_ball _ _)
  clear H
  let e : X := Pi.single 0 1
  have hm : MemLp (fun _ : X => e) 1 (volume.restrict s) := memLp_const _
  let u : Fields s := hm.toLp _
  have hu : ⇑u =ᵐ[volume.restrict s] fun _ => e := hm.coeFn_toLp
  have hu0 : Solenoidal u := by
    intro g hg hk ht
    have hi : Integrable (fun x => fderiv ℝ g x e) volume :=
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hk.fderiv_apply ℝ e)
    calc
      _ = ∫ x in s, fderiv ℝ g x e := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        change u x = e at hx
        simp [pairing, hx, e]
      _ = ∫ x, fderiv ℝ g x e := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ g y e)
          (fun h => hx (ht (tsupport_fderiv_apply_subset ℝ e h)))
      _ = 0 := by
        have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (μ := volume) (f := fun _ : X => (1 : ℝ)) (g := g) (v := e)
          (by simp) (by simpa using hi)
          (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) hk)
          (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
        simpa using h
  let w : X → ℝ := fun x => E u x 0
  have hw : Integrable w volume := by
    have hi := memLp_one_iff_integrable.mp (Lp.memLp (E u))
    rw [← Measure.restrict_univ (μ := (volume : Measure X))]
    let P : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact P.integrable_comp hi
  have hz : ∀ g : X → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, w x * fderiv ℝ g x e) = 0 := by
    intro g hg hk
    have h := hd u hu0 g hg hk (subset_univ _)
    change (∫ x, pairing g x (E u x) ∂(volume.restrict univ)) = 0 at h
    rw [← Measure.restrict_univ (μ := (volume : Measure X))]
    simpa only [pairing, Fin.sum_univ_one] using h
  clear hd hu0
  have hw0 : ∀ᵐ x ∂volume, w x = 0 := by
    apply ae_eq_of_integral_contDiff_smul_eq hw.locallyIntegrable
      (f' := fun _ => (0 : ℝ)) (locallyIntegrable_const _)
    intro φ hφ hk
    let g : X → ℝ := fun x => φ (-x)
    have hg : ContDiff ℝ ∞ g := hφ.comp contDiff_id.neg
    have hkg : HasCompactSupport g := hk.comp_homeomorph (Homeomorph.neg X)
    let L := ContinuousLinearMap.mul ℝ ℝ
    let F := convolution w g L volume
    have hF : ∀ x, HasFDerivAt F (0 : X →L[ℝ] ℝ) x := by
      intro x
      have h := hkg.hasFDerivAt_convolution_right L hw.locallyIntegrable
        (hg.of_le (by simp)) x
      suffices hh : convolution w (fderiv ℝ g) (L.precompR X) volume x = 0 by
        rw [hh] at h
        exact h
      have heq : convolution w (fderiv ℝ g) (L.precompR X) volume x e = 0 := by
        rw [convolution_precompR_apply L hw.locallyIntegrable (hkg.fderiv ℝ)
          (hg.continuous_fderiv (by simp))]
        let a : X → X := fun y => x - y
        have ha : HasCompactSupport (g ∘ a) := hkg.comp_homeomorph (Homeomorph.subLeft x)
        have hzero := hz (g ∘ a) (hg.comp (contDiff_const.sub contDiff_id)) ha
        have hder : ∀ y, fderiv ℝ (g ∘ a) y e = -fderiv ℝ g (x - y) e := by
          intro y
          have hd' := ((hg.differentiable (by simp) (a y)).hasFDerivAt).comp y
            ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
          rw [hd'.fderiv]
          simp [a]
        simp_rw [hder, mul_neg, integral_neg, neg_eq_zero] at hzero
        exact hzero
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v 0 • e := by
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
        have he0 : e 0 = 1 := by simp [e]
        change v 0 = v 0 * e 0
        rw [he0, mul_one]
      rw [hv, map_smul, heq, smul_zero, zero_apply]
    have hconst : F = fun _ => F 0 := funext fun x =>
      is_const_of_fderiv_eq_zero (fun y => (hF y).differentiableAt)
        (fun y => (hF y).fderiv) x 0
    have hInt : Integrable F volume := hw.integrable_convolution L
      (hg.continuous.integrable_of_hasCompactSupport hkg)
    rw [hconst, integrable_const_iff] at hInt
    have h0 : F 0 = 0 := hInt.resolve_right (by
      rw [isFiniteMeasure_iff]
      simp [X, Space, volume_pi])
    have hflip : ∀ t : X, g (0 - t) = φ t := by
      intro t
      unfold g
      rw [zero_sub, neg_neg]
    change (∫ t, w t * g (0 - t)) = 0 at h0
    simp_rw [hflip] at h0
    simpa [mul_comm] using h0
  have h1 := (he u).trans hu
  have hpos : volume s ≠ 0 := (Metric.isOpen_ball.measure_pos volume hs).ne'
  have hn : NeZero (volume.restrict s) := ⟨mt Measure.restrict_eq_zero.mp hpos⟩
  obtain ⟨x, hx, hx'⟩ := ((ae_restrict_of_ae (s := s) hw0).and h1).exists
  change E u x 0 = 0 at hx
  change E u x = e at hx'
  simp [hx', e] at hx
