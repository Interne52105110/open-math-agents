import OMAStatements.S_mo_290554
import Mathlib

/-!
Integrate the square against the directional derivative of the first coordinate. Integration by parts and the square inequality give the estimate in every positive dimension. Compact support allows integration over the whole space.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  intro n Ω hb
  let E := Fin (n + 1) → ℝ
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let R := |B| + 1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨2 * R, by positivity, ?_⟩
  intro u hu hs
  have hcu : HasCompactSupport u :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, hb.subset hs⟩
  let g : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let v : E := fun _ => 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp [v])
  have hg (x : E) : fderiv ℝ g x v = 1 := by rw [g.hasFDerivAt.fderiv]; rfl
  have h2 : ContDiff ℝ 1 (u ^ 2) := hu.pow 2
  have hc2 : HasCompactSupport (u ^ 2) := by rw [sq]; exact hcu.mul_right
  have i2 : Integrable (fun x => u x ^ 2) volume :=
    h2.continuous.integrable_of_hasCompactSupport hc2
  have idu : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume := by
    apply ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    simp only [sq]
    exact (hcu.fderiv ℝ).norm.mul_right
  have idg : Integrable (fun x => fderiv ℝ (u ^ 2) x v * g x) volume :=
    (((h2.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul g.continuous
      ).integrable_of_hasCompactSupport ((hc2.fderiv_apply ℝ v).mul_right)
  have ig : Integrable (fun x => (u ^ 2) x * g x) volume :=
    (h2.continuous.mul g.continuous).integrable_of_hasCompactSupport hc2.mul_right
  have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u ^ 2) (g := g) (v := v) idg (by simp only [hg, mul_one]; exact i2) ig
    (fun x _ => h2.differentiable one_ne_zero x) (fun x _ => g.differentiableAt)
  simp only [hg, mul_one, Pi.pow_apply] at ib
  have bound : ∀ x : E, (-2 : ℝ) * (fderiv ℝ (u ^ 2) x v * g x) ≤
      u x ^ 2 + (2 * R) ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
    intro x
    rw [fderiv_pow 2 (hu.differentiable one_ne_zero x)]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    by_cases hx : x ∈ Ω
    · have h1 : ‖g x‖ ≤ R := (norm_le_pi_norm x 0).trans
        ((hB x hx).trans ((le_abs_self B).trans (by unfold R; linarith)))
      have h3 : ‖fderiv ℝ u x v * g x‖ ≤ ‖fderiv ℝ u x‖ * R := by
        rw [norm_mul]
        exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_of_le_one_right (norm_nonneg _) hv)) h1 (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs] at h3
      have hh := sq_le_sq.mpr (h3.trans (le_abs_self _))
      nlinarith only [hh, sq_nonneg (u x + 2 * (fderiv ℝ u x v * g x))]
    · rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]
      simp [sq_nonneg]
  have hi := integral_mono (idg.const_mul (-2)) (i2.add (idu.const_mul ((2 * R) ^ 2))) bound
  simp only [Pi.add_apply] at hi
  rw [integral_add i2 (idu.const_mul _), integral_const_mul, integral_const_mul] at hi
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => u x ^ 2) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]; norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => ‖fderiv ℝ u x‖ ^ 2) (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]; simp)]
  linarith
