import OMAStatements.S_mo_243633
import Mathlib

/-!
Part 1: every coefficient of the flat metric is a constant function, so both derivatives vanish.
Part 2: deriv log = inv, the yy coefficient is u ↦ u⁻¹ ^ 2 whose derivative is -2 u⁻¹ ^ 3; near y > 0
the inner function equals -2 u⁻¹ ^ 2, whose derivative is 4 u⁻¹ ^ 3, giving 4 / y ^ 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243633.main := by
  have key : ∀ c x : ℝ, OMA.S_mo_243633.LB (fun _ => 1) (fun _ => c) x = 0 := by
    intro c x
    simp only [OMA.S_mo_243633.LB, deriv_const, mul_zero]
  refine ⟨fun i j x => key (if i ≠ j then 0 else if i = 0 then -1 else if i = 1 then (1 : ℝ) ^ 2 else 1) x,
    fun y hy => ?_⟩
  have hy0 : y ≠ 0 := hy.ne'
  have hm : OMA.S_mo_243633.metric (deriv Real.log) 1 1 = fun u => u⁻¹ ^ 2 := by
    funext u
    rw [OMA.S_mo_243633.metric, Real.deriv_log', if_neg (by decide : ¬((1 : Fin 4) ≠ 1)),
      if_neg (by decide : ¬((1 : Fin 4) = 0)), if_pos (rfl : (1 : Fin 4) = 1)]
  have hf : ∀ u : ℝ, u ≠ 0 → HasDerivAt (fun u : ℝ => u⁻¹ ^ 2) (-2 * u⁻¹ ^ 3) u := by
    intro u hu
    have h1 := (hasDerivAt_inv hu).fun_pow 2
    refine h1.congr_deriv ?_
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    ring
  have heq : (fun u : ℝ => u⁻¹⁻¹ * deriv (fun u : ℝ => u⁻¹ ^ 2) u) =ᶠ[nhds y]
      (fun u : ℝ => -2 * u⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_nhds hy] with u hu
    rw [inv_inv, (hf u hu.ne').deriv]
    linear_combination (-2 * u⁻¹ ^ 2) * mul_inv_cancel₀ hu.ne'
  have hg : HasDerivAt (fun u : ℝ => u⁻¹⁻¹ * deriv (fun u : ℝ => u⁻¹ ^ 2) u) (4 * y⁻¹ ^ 3) y :=
    (((hf y hy0).const_mul (-2)).congr_of_eventuallyEq heq).congr_deriv (by ring)
  have hLB : OMA.S_mo_243633.LB (deriv Real.log) (OMA.S_mo_243633.metric (deriv Real.log) 1 1) y
      = 4 / y ^ 2 := by
    rw [OMA.S_mo_243633.LB, hm, Real.deriv_log', hg.deriv, inv_inv]
    linear_combination (4 * y⁻¹ ^ 2) * mul_inv_cancel₀ hy0
  refine ⟨hLB, ?_⟩
  rw [hLB]
  positivity
