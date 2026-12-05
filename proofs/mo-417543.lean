import OMAStatements.S_mo_417543
import Mathlib

/-!
Write the field as `(g y)⁻¹ • ν y` and apply the product rule for `fderiv`.
The derivative is `(g x)⁻¹ • Dν + (-(g x ^ 2)⁻¹ • Dg).smulRight (ν x)`; the trace is linear
and the trace of the rank-one term `f.smulRight v` is `f v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417543.main := by
  intro n F x hV hne g ν
  have hg : DifferentiableAt ℝ g x := hV.norm ℝ hne
  have hgx : g x ≠ 0 := norm_ne_zero_iff.mpr hne
  have hc : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x :=
    (hasDerivAt_inv hgx).comp_hasFDerivAt x hg.hasFDerivAt
  have hν' : DifferentiableAt ℝ ν x := hc.differentiableAt.smul hV
  have hν : HasFDerivAt ν (fderiv ℝ ν x) x := hν'.hasFDerivAt
  have heq : (fun y => (g y ^ 2)⁻¹ • gradient F y) = fun y => (g y)⁻¹ • ν y := by
    funext y
    simp only [ν, smul_smul, pow_two, mul_inv]
  have hd : fderiv ℝ (fun y => (g y)⁻¹ • ν y) x =
      (g x)⁻¹ • fderiv ℝ ν x + ((-(g x ^ 2)⁻¹) • fderiv ℝ g x).smulRight (ν x) :=
    (hc.smul hν).fderiv
  have hsr : ((((-(g x ^ 2)⁻¹) • fderiv ℝ g x).smulRight (ν x) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (((-(g x ^ 2)⁻¹) • fderiv ℝ g x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).smulRight (ν x) := rfl
  unfold OMA.S_mo_417543.divField
  rw [heq, hd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, hsr,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul, smul_eq_mul]
  ring
