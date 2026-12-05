import OMAStatements.S_mo_232888
import Mathlib

/-!
For each ε the inner derivative is deriv u x + ε * deriv v x by linearity, so the function of ε is a
product of two affine functions of ε; the product rule at ε = 0 gives the result.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have h1 : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    rw [deriv_fun_add hu (hv.const_mul ε), deriv_const_mul ε hv]
  simp only [h1]
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (v x)).const_add (u x)).mul
    (((hasDerivAt_id' (0:ℝ)).mul_const (deriv v x)).const_add (deriv u x))
  exact h.deriv.trans (by ring)
