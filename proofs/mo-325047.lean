import OMAStatements.S_mo_325047
import Mathlib

/-!
Differentiate the weighted first derivative by the product rule.
The positive lower endpoint ensures continuity of all the real powers
and quotients needed for integration by parts.
-/

open OMA.S_mo_325047 in
theorem OMA.solution : type_of% @OMA.S_mo_325047.main := by
  intro ν
  have prod (f h : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hf : HasDerivAt f (h r) r) :
      HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f t)
        (2 * r ^ (1 + 2 * ν) * (1 / 2 * h r + (1 + 2 * ν) / (2 * r) * f r)) r := by
    convert! (Real.hasDerivAt_rpow_const (p := 1 + 2 * ν) (Or.inl hr.ne')).mul hf using 1
    rw [Real.rpow_sub_one hr.ne']
    field_simp
    ring
  refine ⟨prod, ?_, ?_⟩
  · intro r hr
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'), ?_, ?_⟩
    · convert! (Real.hasDerivAt_rpow_const (p := -2 * ν - 1)
        (Or.inl hr.ne')).const_mul (-2 * ν) using 1
      rw [show -2 * ν - 1 - 1 = -2 * ν - 2 by ring]
      ring
    · rw [show -2 * ν - 2 = -2 * ν - 1 - 1 by ring, Real.rpow_sub_one hr.ne']
      field_simp
      ring
  · intro a b f h g j ha hab cf ch cg cj df dg
    let F := fun r : ℝ => r ^ (1 + 2 * ν) * f r
    let H := fun r : ℝ => 2 * r ^ (1 + 2 * ν) * (1 / 2 * h r + (1 + 2 * ν) / (2 * r) * f r)
    have cp : ContinuousOn (fun r : ℝ => r ^ (1 + 2 * ν)) (Set.Icc a b) :=
      continuousOn_id.rpow_const fun r hr => Or.inl (ha.trans_le hr.1).ne'
    have cF : ContinuousOn F (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact cp.mul cf
    have cH : ContinuousOn H (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_const.mul cp).mul ((continuousOn_const.mul ch).add
        ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun r hr => mul_ne_zero two_ne_zero (ha.trans_le hr.1).ne')).mul cf))
    rw [← Set.uIcc_of_le hab] at cg cj
    have dF : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt F (H x) x := by
      rw [min_eq_left hab, max_eq_right hab]
      exact fun x hx => prod f h x (ha.trans hx.1) (df x hx)
    have dG : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt g (j x) x := by
      rwa [min_eq_left hab, max_eq_right hab]
    have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      cF cg dF dG (cH.intervalIntegrable) (cj.intervalIntegrable)
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at e
    refine Eq.trans ?_ e
    apply intervalIntegral.integral_congr
    intro x _
    unfold H
    ring
