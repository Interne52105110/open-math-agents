import OMAStatements.S_mo_237233
import Mathlib

/-!
Integrate by parts twice: once with U = u^2 and V = v, once with U = u'' and V = v.
The boundary terms vanish by periodicity, and the remaining integrals combine linearly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237233.main := by
  intro u v a hu hv hup hu2p hvp
  have h3 : ContDiff ℝ (2 + 1) u := hu
  have hd1 : ContDiff ℝ (1 + 1) (deriv u) := h3.deriv'
  have hd2 : ContDiff ℝ (0 + 1) (deriv (deriv u)) := hd1.deriv'
  have hd3 : ContDiff ℝ 0 (deriv (deriv (deriv u))) := hd2.deriv'
  have hcu : Continuous u := hu.continuous
  have hcu1 : Continuous (deriv u) := hd1.continuous
  have hcu3 : Continuous (deriv (deriv (deriv u))) := hd3.continuous
  have hcv : Continuous v := hv.continuous
  have hdu : Differentiable ℝ u := (contDiff_succ_iff_deriv.mp h3).1
  have hdu2 : Differentiable ℝ (deriv (deriv u)) := (contDiff_succ_iff_deriv.mp hd2).1
  have hdv : Differentiable ℝ v := (contDiff_one_iff_deriv.mp hv).1
  have hcv1 : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hv).2
  have hpu : u 1 = u 0 := by
    have h := hup 0
    rwa [zero_add] at h
  have hpu2 : deriv (deriv u) 1 = deriv (deriv u) 0 := by
    have h := hu2p 0
    rwa [zero_add] at h
  have hpv : v 1 = v 0 := by
    have h := hvp 0
    rwa [zero_add] at h
  have ibp1 : (∫ x in (0:ℝ)..1, u x * u x * deriv v x) = u 1 * u 1 * v 1 - u 0 * u 0 * v 0 -
      ∫ x in (0:ℝ)..1, (deriv u x * u x + u x * deriv u x) * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hdu x).hasDerivAt.mul (hdu x).hasDerivAt) (fun x _ => (hdv x).hasDerivAt)
      (((hcu1.mul hcu).add (hcu.mul hcu1)).intervalIntegrable 0 1) (hcv1.intervalIntegrable 0 1)
  have ibp2 : (∫ x in (0:ℝ)..1, deriv (deriv u) x * deriv v x) =
      deriv (deriv u) 1 * v 1 - deriv (deriv u) 0 * v 0 -
      ∫ x in (0:ℝ)..1, deriv (deriv (deriv u)) x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hdu2 x).hasDerivAt) (fun x _ => (hdv x).hasDerivAt)
      (hcu3.intervalIntegrable 0 1) (hcv1.intervalIntegrable 0 1)
  rw [hpu, hpv] at ibp1
  rw [hpu2, hpv] at ibp2
  have hi1 : IntervalIntegrable (fun x => u x * u x * deriv v x) MeasureTheory.volume 0 1 :=
    ((hcu.mul hcu).mul hcv1).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x => u x * deriv u x * v x) MeasureTheory.volume 0 1 :=
    ((hcu.mul hcu1).mul hcv).intervalIntegrable 0 1
  have hA : IntervalIntegrable (fun x => -3 * (u x * deriv u x * v x)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((hcu.mul hcu1).mul hcv)).intervalIntegrable 0 1
  have hB : IntervalIntegrable (fun x => a * (deriv (deriv (deriv u)) x * v x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hcu3.mul hcv)).intervalIntegrable 0 1
  have e1 : (∫ x in (0:ℝ)..1, u x * (u x * deriv v x - v x * deriv u x)) =
      (∫ x in (0:ℝ)..1, u x * u x * deriv v x) - ∫ x in (0:ℝ)..1, u x * deriv u x * v x := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1
    funext x
    ring
  have e2 : (∫ x in (0:ℝ)..1, (deriv u x * u x + u x * deriv u x) * v x) =
      2 * ∫ x in (0:ℝ)..1, u x * deriv u x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  have e3 : (∫ x in (0:ℝ)..1, (-3 * u x * deriv u x - a * deriv (deriv (deriv u)) x) * v x) =
      ∫ x in (0:ℝ)..1, (-3 * (u x * deriv u x * v x) - a * (deriv (deriv (deriv u)) x * v x)) := by
    congr 1
    funext x
    ring
  rw [intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e3
  linear_combination e1 + ibp1 - e2 + a * ibp2 - e3
