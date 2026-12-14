import OMAStatements.S_mo_188028
import Mathlib

/-!
Integrate the time derivative of the energy density and use Fubini on
the compact rectangle. The energy identity and the nonnegativity of
the square of the difference give the required estimate.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro p L T u v w f hp hL hT hu hv hw hf hd he
  have hp0 : 0 < p := by linarith
  let D := fun t x => p * |u t x| ^ (p - 2) * u t x * v t x
  have cd : Continuous (fun z : ℝ × ℝ => D z.1 z.2) := by
    have hc : Continuous (fun x : ℝ => p * |x| ^ (p - 2) * x) := by
      have h : ContDiff ℝ 1 (fun x : ℝ => |x| ^ p) := by
        simpa only [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hp)
      have eq : deriv (fun x : ℝ => |x| ^ p) = fun x => p * |x| ^ (p - 2) * x :=
        funext fun x => (hasDerivAt_abs_rpow x hp).deriv
      rw [← eq]
      exact h.continuous_deriv le_rfl
    exact (hc.comp hu).mul hv
  have slice {g : ℝ → ℝ → ℝ} (h : Continuous (fun z : ℝ × ℝ => g z.1 z.2)) (t : ℝ) :
      Continuous (g t) := h.comp (continuous_const.prodMk continuous_id)
  have int {g : ℝ → ℝ → ℝ} (h : Continuous (fun z : ℝ × ℝ => g z.1 z.2)) :
      IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L, g t x) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := g) h 0 L).intervalIntegrable _ _
  have energy : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, D t x) =
      (∫ x in (0 : ℝ)..L, |u T x| ^ p) - ∫ x in (0 : ℝ)..L, |u 0 x| ^ p := by
    have hi (t : ℝ) : IntervalIntegrable (fun x => |u t x| ^ p) volume 0 L :=
      ((slice hu t).abs.rpow_const (fun _ => Or.inr hp0.le)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hi T) (hi 0)]
    trans ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..T, D t x
    · simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hL.le]
      apply integral_integral_swap (f := D)
      rw [Measure.prod_restrict]
      exact (cd.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    · apply intervalIntegral.integral_congr
      intro x _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => |u t x| ^ p) (f' := fun t => D t x)
        (fun t _ => by
          have h := (hasDerivAt_abs_rpow (u t x) hp).comp t (hd t x)
          exact h)
        ((show Continuous (fun t => D t x) from
          cd.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have iw := int (g := fun t x => w t x ^ 2) (hw.pow 2)
  have iff' := int (g := fun t x => f t x ^ 2) (hf.pow 2)
  have bound : (∫ t in (0 : ℝ)..T, (∫ x in (0 : ℝ)..L, w t x ^ 2) +
      (2 / p) * ∫ x in (0 : ℝ)..L, D t x) ≤
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, f t x ^ 2 := by
    apply intervalIntegral.integral_mono hT (iw.add ((int cd).const_mul _)) iff'
    intro t
    have cw := slice hw t
    have cf := slice hf t
    have hy := intervalIntegral.integral_mono (μ := volume)
      (f := fun x => (2 : ℝ) * (f t x * w t x))
      (g := fun x => f t x ^ 2 + w t x ^ 2) hL.le
      ((continuous_const.mul (cf.mul cw)).intervalIntegrable 0 L)
      (((cf.pow 2).add (cw.pow 2)).intervalIntegrable 0 L)
      (show (fun x => (2 : ℝ) * (f t x * w t x)) ≤ fun x => f t x ^ 2 + w t x ^ 2
        from fun x => by nlinarith [sq_nonneg (f t x - w t x)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (f := fun x => f t x ^ 2) (g := fun x => w t x ^ 2)
      ((cf.pow 2).intervalIntegrable _ _) ((cw.pow 2).intervalIntegrable _ _)] at hy
    have eq : D t = fun x => p * (|u t x| ^ (p - 2) * u t x * v t x) := by
      funext x
      unfold D
      ring
    change (∫ x in (0 : ℝ)..L, w t x ^ 2) + (2 / p) * (∫ x in (0 : ℝ)..L, D t x) ≤
      ∫ x in (0 : ℝ)..L, f t x ^ 2
    rw [eq, intervalIntegral.integral_const_mul, ← mul_assoc, div_mul_cancel₀ _ hp0.ne']
    linarith [he t]
  rw [intervalIntegral.integral_add iw ((int cd).const_mul _),
    intervalIntegral.integral_const_mul, energy] at bound
  rw [show (2 : ℝ) / p = 2 * (1 / p) by ring] at bound
  linarith only [bound]
