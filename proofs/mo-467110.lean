import OMAStatements.S_mo_467110
import Mathlib

/-!
Take `μ x = |x|` and the flow `Φ t x = x * exp t` for `x ≥ 0`, `Φ t x = x * exp (-t)` for `x < 0`.
It solves the integral equation, but for `t > 0` its one-sided derivatives at `0` are `exp t` and
`exp (-t)`, which differ, so `Φ t` is not differentiable at `0`; the last clause is the same fact
written with little-o.
-/

open Asymptotics Topology in
theorem OMA.solution : type_of% @OMA.S_mo_467110.main := by
  have key : ∀ t : ℝ, t > 0 → ∀ d : ℝ, ¬ HasDerivAt
      (fun x : ℝ => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t)) d 0 := by
    intro t ht d h
    have h1 : HasDerivWithinAt (fun x : ℝ => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t))
        (Real.exp t) (Set.Ici 0) 0 :=
      (hasDerivAt_mul_const (Real.exp t)).hasDerivWithinAt.congr
        (fun y hy => if_pos (Set.mem_Ici.mp hy)) (if_pos le_rfl)
    have h2 : HasDerivWithinAt (fun x : ℝ => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t))
        (Real.exp (-t)) (Set.Iic 0) 0 := by
      refine (hasDerivAt_mul_const (Real.exp (-t))).hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      rcases (Set.mem_Iic.mp hy).lt_or_eq with hlt | heq
      · exact if_neg (not_le.mpr hlt)
      · simp [heq]
    have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt h1
    have e2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt h2
    have e3 : t = -t := Real.exp_injective (e1.symm.trans e2)
    linarith
  refine ⟨fun x => |x|, fun t x => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t),
    ?_, ?_, ?_, ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
  · intro t x
    show (if 0 ≤ x then x * Real.exp t else x * Real.exp (-t)) =
      x + ∫ s in (0 : ℝ)..t, |(if 0 ≤ x then x * Real.exp s else x * Real.exp (-s))|
    by_cases hx : 0 ≤ x
    · have hfun : (fun s : ℝ => |(if 0 ≤ x then x * Real.exp s else x * Real.exp (-s))|) =
          fun s => x * Real.exp s := by
        funext s
        rw [if_pos hx]
        exact abs_of_nonneg (mul_nonneg hx (Real.exp_pos s).le)
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, if_pos hx]
      ring
    · have hneg : x < 0 := not_le.mp hx
      have hfun : (fun s : ℝ => |(if 0 ≤ x then x * Real.exp s else x * Real.exp (-s))|) =
          fun s => -x * Real.exp (-s) := by
        funext s
        rw [if_neg hx, abs_of_neg (mul_neg_of_neg_of_pos hneg (Real.exp_pos _))]
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp, neg_zero, Real.exp_zero,
        if_neg hx]
      ring
  · intro t ht hd
    exact key t ht _ hd.hasDerivAt
  · rintro t ht ⟨d, hd⟩
    exact key t ht d (hasDerivAt_iff_isLittleO.mpr hd)
