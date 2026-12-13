import OMAStatements.S_mo_486812
import Mathlib

/-!
Expand the square and integrate the mixed term by parts. The boundary terms vanish,
so each weighted square is bounded by the total energy.
-/

open MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  intro L μ f u v w hL hμ hw hu hv h0 h1 hf
  rw [← Set.uIcc_of_le hL.le] at hw hu hv hf
  have cu : ContinuousOn u (Set.uIcc 0 L) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Set.uIcc 0 L) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hi := integral_mul_deriv_eq_deriv_mul hu hv
    cv.intervalIntegrable hw.intervalIntegrable
  simp only [h1, h0, zero_mul, sub_zero, zero_sub, ← sq] at hi
  let A := ∫ x in (0 : ℝ)..L, w x ^ 2
  let B := ∫ x in (0 : ℝ)..L, v x ^ 2
  let C := ∫ x in (0 : ℝ)..L, u x ^ 2
  let D := ∫ x in (0 : ℝ)..L, f x ^ 2
  have he : A + 2 * μ * B + μ ^ 2 * C = D := by
    have hh : D = ∫ x in (0 : ℝ)..L,
        w x ^ 2 - 2 * μ * (u x * w x) + μ ^ 2 * u x ^ 2 := by
      apply integral_congr
      intro x hx
      dsimp only
      rw [← hf x hx]
      ring
    have ia : IntervalIntegrable (fun x => w x ^ 2) volume 0 L := (hw.pow 2).intervalIntegrable
    have ib : IntervalIntegrable (fun x => 2 * μ * (u x * w x)) volume 0 L :=
      (continuousOn_const.mul (cu.mul hw)).intervalIntegrable
    have ic : IntervalIntegrable (fun x => μ ^ 2 * u x ^ 2) volume 0 L :=
      (continuousOn_const.mul (cu.pow 2)).intervalIntegrable
    rw [hh, integral_add (ia.sub ib) ic, integral_sub ia ib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi]
    unfold A B C
    ring
  have ha : 0 ≤ A := integral_nonneg hL.le fun x _ => sq_nonneg (w x)
  have hb : 0 ≤ B := integral_nonneg hL.le fun x _ => sq_nonneg (v x)
  have hc : 0 ≤ C := integral_nonneg hL.le fun x _ => sq_nonneg (u x)
  have hb' : 0 ≤ 2 * μ * B := by positivity
  have hc' : 0 ≤ μ ^ 2 * C := by positivity
  refine ⟨he, ?_⟩
  change A + B + C ≤ (1 + 1 / (2 * μ) + 1 / μ ^ 2) * D
  rw [add_mul, add_mul, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  exact add_le_add (add_le_add (by linarith) ((le_div_iff₀ (by positivity)).mpr
    (by linarith))) ((le_div_iff₀ (by positivity)).mpr (by linarith))
