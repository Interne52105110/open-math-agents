import OMAStatements.S_mo_292943
import Mathlib

/-!
Integrate the time derivative of the wave energy density and swap the
integrals. The spatial flux at the boundary cancels the oscillator term.
-/

open MeasureTheory Set OMA.S_mo_292943 in
theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t u a v b c w z hL ht du dv ux vx dw hc hT h0 hw hz wave bd ode
  let F := fun s x => u s x * a s x + v s x * c s x
  let E := fun s x => u s x ^ 2 + v s x ^ 2
  have int {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 r)) :
      IntervalIntegrable f volume 0 r :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hr])
  have hi : IntegrableOn (Function.uncurry F) (uIoc 0 t ×ˢ uIoc 0 L) := by
    rw [uIoc_of_le ht, uIoc_of_le hL]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have time (x : ℝ) (hx : x ∈ Icc 0 L) :
      (∫ s in (0:ℝ)..t, F s x) = (1/2:ℝ) * (E t x - E 0 x) := by
    have cs : ContinuousOn (fun s => F s x) (Icc 0 t) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩)
    rw [mul_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (1/2:ℝ) * E s x) _ (int ht cs)
    rw [uIcc_of_le ht]
    intro s hs
    convert! (((du s hs x hx).pow 2).add ((dv s hs x hx).pow 2)).const_mul (1/2:ℝ) using 1
    unfold F
    ring
  have space (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in (0:ℝ)..L, F s x) = -(w s * z s) - w s ^ 2 := by
    have cx : ContinuousOn (F s) (Icc 0 L) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
    have h : (∫ x in (0:ℝ)..L, F s x) = u s L * v s L - u s 0 * v s 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => u s x * v s x) _ (int hL cx)
      rw [uIcc_of_le hL]
      intro x hx
      convert! (ux s hs x hx).mul (vx s hs x hx) using 1
      unfold F
      rw [wave s hs x hx]
      ring
    rw [h, (bd s hs).1, (bd s hs).2]
    linear_combination w s * ode s hs
  have iw : IntervalIntegrable (fun s => w s * z s) volume 0 t := int ht (hw.mul hz)
  have im : IntervalIntegrable (fun s => -(w s * z s)) volume 0 t := iw.neg
  have ip : IntervalIntegrable (fun s => w s ^ 2) volume 0 t := int ht (hw.pow 2)
  have it : IntervalIntegrable (E t) volume 0 L := int hL hT
  have iz : IntervalIntegrable (E 0) volume 0 L := int hL h0
  have osc : (∫ s in (0:ℝ)..t, w s * z s) = (1/2:ℝ) * w t ^ 2 - (1/2:ℝ) * w 0 ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (1/2:ℝ) * w s ^ 2) _ iw
    rw [uIcc_of_le ht]
    intro s hs
    convert! ((dw s hs).pow 2).const_mul (1/2:ℝ) using 1
    ring
  have et : EqOn (fun x => ∫ s in (0:ℝ)..t, F s x)
      (fun x => (1/2:ℝ) * (E t x - E 0 x)) (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    exact fun x hx => time x hx
  have es : EqOn (fun s => ∫ x in (0:ℝ)..L, F s x)
      (fun s => -(w s * z s) - w s ^ 2) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact fun s hs => space s hs
  have h := intervalIntegral_intervalIntegral_swap (F := F) hi
  rw [intervalIntegral.integral_congr es, intervalIntegral.integral_congr et,
    intervalIntegral.integral_sub im ip, intervalIntegral.integral_neg,
    osc, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub it iz] at h
  unfold coupledEnergy
  unfold E at h
  have hp := intervalIntegral.integral_nonneg (μ := volume) ht (f := fun s => w s ^ 2) (fun _ _ => sq_nonneg _)
  constructor <;> linarith
