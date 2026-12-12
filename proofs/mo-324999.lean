import OMAStatements.S_mo_324999
import Mathlib

/-!
Reflection changes the sign after each derivative, so every even derivative remains symmetric. At the fixed point its derivative equals its own negative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  rintro f _ hs i ⟨k, rfl⟩
  have symm (m : ℕ) : (fun x => iteratedDeriv (2 * m) f (2 - x)) =
      iteratedDeriv (2 * m) f := by
    induction m with
    | zero => simpa using funext hs
    | succ m ih =>
      have h : (fun x => deriv (iteratedDeriv (2 * m) f) (2 - x)) =
          -deriv (iteratedDeriv (2 * m) f) := by
        funext x
        have e := congrArg (fun g : ℝ → ℝ => deriv g x) ih
        rw [deriv_comp_const_sub] at e
        exact (neg_neg _).symm.trans (congrArg Neg.neg e)
      funext x
      have e := congrArg (fun g : ℝ → ℝ => deriv g x) h
      rw [deriv_comp_const_sub, deriv.neg] at e
      rw [Nat.mul_succ, iteratedDeriv_succ, iteratedDeriv_succ]
      exact neg_injective e
  have e := congrArg (fun g : ℝ → ℝ => deriv g 1) (symm k)
  rw [deriv_comp_const_sub, show (2 : ℝ) - 1 = 1 by norm_num] at e
  rw [iteratedDeriv_succ]
  linarith
