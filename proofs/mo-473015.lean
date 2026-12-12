import OMAStatements.S_mo_473015
import Mathlib

/-!
Integrate the negative product of the function and its second x derivative
over a period rectangle. Its horizontal integrals are nonnegative energies
and its vertical integrals are nonpositive by harmonicity. Fubini and
continuity force the horizontal derivative to vanish.
-/

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473015.main) := by
  rintro ⟨s₀,u,px,py,reg,lap,mixed⟩
  have energy (f : ℝ → ℝ) (df : Differentiable ℝ f) (dd : Differentiable ℝ (deriv f))
      (cc : Continuous (deriv (deriv f))) (per : ∀ x, f (x+1) = f x) (a : ℝ) :
      (∫ x in a..a+1, -(f x * deriv (deriv f) x)) =
      ∫ x in a..a+1, (deriv f x)^2 := by
    have ep : deriv f (a+1) = deriv f a := by
      rw [← deriv_comp_add_const, show (fun x => f (x+1)) = f from funext per]
    have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := a) (b := a+1) (u := f) (v := deriv f) (u' := deriv f) (v' := deriv (deriv f))
      (fun x _ => (df x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => (dd x).hasDerivAt.hasDerivWithinAt)
      (dd.continuous.intervalIntegrable _ _) (cc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, e, per, ep, sub_self, zero_sub, neg_neg]
    simp only [sq]
  have constant (s x : ℝ) : u x 0 s = u 0 0 s := by
    obtain ⟨dx,dxx,dy,dyy,cu,_,_,cx,cy⟩ := reg s
    apply is_const_of_deriv_eq_zero (f := fun t => u t 0 s) (dx 0)
    intro a
    let K := fun y x => -(u x y s * deriv (deriv (fun r => u r y s)) x)
    let E := fun y => ∫ x in a..a+1, K y x
    have ck : Continuous (Function.uncurry K) := (cu.mul cx).neg.comp continuous_swap
    have ce : Continuous E :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ck _ _
    have ha : a < a+1 := by linarith
    have ex (y : ℝ) : E y = ∫ x in a..a+1, (deriv (fun r => u r y s) x)^2 :=
      energy (fun r => u r y s) (dx y) (dxx y)
        (cx.comp (continuous_id.prodMk continuous_const)) (fun x => px x y s) a
    have nonneg (y : ℝ) : 0 ≤ E y := by
      rw [ex]
      exact intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
    by_contra hn
    have pos : 0 < E 0 := by
      rw [ex]
      exact intervalIntegral.integral_pos ha (((dxx 0).continuous.pow 2).continuousOn)
        (fun _ _ => sq_nonneg _) ⟨a, left_mem_Icc.mpr ha.le, sq_pos_of_ne_zero hn⟩
    have he : 0 < ∫ y in (0 : ℝ)..1, E y :=
      intervalIntegral.integral_pos zero_lt_one ce.continuousOn (fun y _ => nonneg y)
        ⟨0, left_mem_Icc.mpr zero_le_one, pos⟩
    have ik : IntegrableOn (Function.uncurry K) (uIoc 0 1 ×ˢ uIoc a (a+1)) := by
      rw [uIoc_of_le zero_le_one, uIoc_of_le ha.le]
      exact (ck.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    unfold E at he
    rw [intervalIntegral_intervalIntegral_swap ik] at he
    refine (not_lt_of_ge (show (∫ x in a..a+1, ∫ y in (0 : ℝ)..1, K y x) ≤ 0 from ?_)) he
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg ha.le
    intro x _
    have ey := energy (fun r => u x r s) (dy x) (dyy x)
      (cy.comp (continuous_const.prodMk continuous_id)) (fun y => py x y s) 0
    rw [zero_add] at ey
    rw [← intervalIntegral.integral_neg]
    refine le_trans (b := ∫ y in (0 : ℝ)..1, (deriv (fun r => u x r s) y)^2)
      (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)) ?_
    rw [← ey]
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [K]
    linear_combination -u x y s * lap x y s
  have e : (fun x => deriv (fun s => u x 0 s) s₀) = fun _ => deriv (fun s => u 0 0 s) s₀ := by
    funext x
    rw [show (fun s => u x 0 s) = fun s => u 0 0 s from funext fun s => constant s x]
  rw [e, deriv_const] at mixed
  exact zero_ne_one mixed
