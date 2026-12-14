import OMAStatements.S_mo_422294
import Mathlib

/-!
The common potential cancels in the derivative of the Wronskian.
Differentiate the three exponential terms twice and check the matching equations.
-/

open OMA.S_mo_422294 in
theorem OMA.solution : type_of% @OMA.S_mo_422294.main := by
  constructor
  · intro V E u v hu hv hdu hdv
    have h (x : ℝ) : HasDerivAt (wronskian u v) 0 x := by
      convert! (((hu x).hasDerivAt.mul (hdv x)).sub
        ((hdu x).mul (hv x).hasDerivAt)) using 1
      ring
    exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
      (fun x => (h x).deriv)
  intro V E hE hV k l R T f g
  have hk : 0 < k := Real.sqrt_pos.mpr hE
  have hl : 0 < l := Real.sqrt_pos.mpr (sub_pos.mpr hV)
  have he : (k : ℂ) ^ 2 = E := by exact_mod_cast Real.sq_sqrt hE.le
  have hv : (l : ℂ) ^ 2 = (E : ℂ) - V := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hV.le)
  let a := Complex.I * (k : ℂ)
  let b := Complex.I * (l : ℂ)
  have ha : a ^ 2 = -(E : ℂ) := by unfold a; rw [mul_pow, Complex.I_sq, he, neg_one_mul]
  have hb : b ^ 2 = (V : ℂ) - E := by
    unfold b
    rw [mul_pow, Complex.I_sq, hv]
    ring
  have wave (c : ℂ) (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c * t))
      (Complex.exp (c * x) * c) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp.const_mul c).cexp)
  have back (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-(a * t)))
      (Complex.exp (-(a * x)) * (-a)) x := by
    simpa using wave (-a) x
  have df : deriv f = fun x : ℝ =>
      Complex.exp (a * x) * a + R * (Complex.exp (-(a * x)) * (-a)) :=
    funext fun x => ((wave a x).add ((back x).const_mul (R : ℂ))).deriv
  have dg : deriv g = fun x : ℝ => (T : ℂ) * (Complex.exp (b * x) * b) :=
    funext fun x => ((wave b x).const_mul (T : ℂ)).deriv
  have hsum : 1 + R = T := by unfold R T; field_simp; ring
  have hprod : k - R * k = T * l := by unfold R T; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [df, ← ha]
    convert! (((wave a x).mul_const a).add
      (((back x).mul_const (-a)).const_mul (R : ℂ))) using 1
    change a ^ 2 * (Complex.exp (a * x) + R * Complex.exp (-(a * x))) = _
    ring
  · intro x
    rw [dg, ← hb]
    convert! (((wave b x).mul_const b).const_mul (T : ℂ)) using 1
    change b ^ 2 * (T * Complex.exp (b * x)) = _
    ring
  · simp only [f, g, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    exact_mod_cast hsum
  · rw [df, dg]
    simp [a, b]
    have hc : (k : ℂ) - R * k = T * l := by exact_mod_cast hprod
    linear_combination Complex.I * hc
  · unfold R T
    field_simp
    ring
