import OMAStatements.S_mo_409448
import Mathlib

/-!
Expand the radial vector in coordinates and use symmetry to identify the integrand as a product derivative. The second equality is pointwise on the set.
-/

open OMA.S_mo_409448 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409448.main := by
  intro d ω D hd hc hs
  constructor
  · intro x j
    have hex (t : ℝ) :
        (∑ i, x i * D (t • x) i (Pi.single j 1)) = D (t • x) j x := by
      have hx : (∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) = x := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        _ = D (t • x) j (∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hs, map_smul, smul_eq_mul]
        _ = _ := by rw [hx]
    simp_rw [hex]
    have hω : Continuous (fun z => ω z j) := continuous_iff_continuousAt.mpr
      fun z => (hd z j).continuousAt
    have hder (t : ℝ) : HasDerivAt (fun s : ℝ => s * ω (s • x) j)
        (ω (t • x) j + t * D (t • x) j x) t := by
      have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id' t).smul_const x
      simpa only [one_mul, Function.comp_def] using!
        (hasDerivAt_id' t).mul ((hd (t • x) j).comp_hasDerivAt t ht)
    have hcont : Continuous (fun t : ℝ => ω (t • x) j + t * D (t • x) j x) :=
      (hω.comp (continuous_id.smul continuous_const)).add
        (continuous_id.mul (((hc j).comp (continuous_id.smul continuous_const)).clm_apply continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcont.intervalIntegrable _ _)]
    simp
  · intro U μ f hU h
    apply setIntegral_congr_fun hU
    intro x hx
    simp_rw [h x hx]
