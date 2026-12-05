import OMAStatements.S_mo_315929
import Mathlib

/-!
The translations x ↦ x + t and the scalings x ↦ exp t * x are smooth one-parameter groups
preserving the flat connection on ℝ. Their generators 1 and x are linearly independent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315929.main := by
  unfold OMA.S_mo_315929.InfAffine OMA.S_mo_315929.PreservesFlat
  refine ⟨fun _ => 1, fun x => x, ⟨fun t x => x + t, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun t x => Real.exp t * x, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_snd.add contDiff_fst
  · intro x
    show x + 0 = x
    exact add_zero x
  · intro s t x
    show x + (s + t) = x + t + s
    ring
  · intro t X Y _ _ x
    beta_reduce
    have hd : ∀ y : ℝ, deriv (fun x : ℝ => x + t) y = 1 := fun y =>
      ((hasDerivAt_id' y).add_const t).deriv
    simp only [hd, one_mul]
    rw [deriv_comp_add_const Y (-t) (x + t), add_neg_cancel_right]
  · intro x
    show HasDerivAt (fun t => x + t) 1 0
    exact (hasDerivAt_id' (0 : ℝ)).const_add x
  · exact (Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd
  · intro x
    show Real.exp 0 * x = x
    rw [Real.exp_zero, one_mul]
  · intro s t x
    show Real.exp (s + t) * x = Real.exp s * (Real.exp t * x)
    rw [Real.exp_add, mul_assoc]
  · intro t X Y _ hY x
    beta_reduce
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : ∀ y : ℝ, deriv (fun x : ℝ => Real.exp t * x) y = Real.exp t := fun y => by
      rw [((hasDerivAt_id' y).const_mul (Real.exp t)).deriv, mul_one]
    have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
    have key : ∀ z : ℝ, HasDerivAt (fun z => Real.exp t * Y (Real.exp (-t) * z))
        (deriv Y (Real.exp (-t) * z)) z := fun z => by
      have h1 := ((hYd (Real.exp (-t) * z)).hasDerivAt.comp z
        ((hasDerivAt_id' z).const_mul (Real.exp (-t)))).const_mul (Real.exp t)
      exact h1.congr_deriv (by linear_combination (deriv Y (Real.exp (-t) * z)) * he)
    simp only [hd]
    rw [(key _).deriv]
    have hx : Real.exp (-t) * (Real.exp t * x) = x := by
      rw [← mul_assoc, mul_comm (Real.exp (-t)), he, one_mul]
    rw [hx]
    ring
  · intro x
    show HasDerivAt (fun t => Real.exp t * x) x 0
    have h := (Real.hasDerivAt_exp 0).mul_const x
    rwa [Real.exp_zero, one_mul] at h
  · intro a b h
    have h0 := h 0
    have h1 := h 1
    norm_num at h0 h1
    exact ⟨h0, by linarith⟩
