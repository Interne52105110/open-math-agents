import OMAStatements.S_mo_227735
import Mathlib

/-!
L is affine in each variable, so each derivative is obtained from the derivative of the identity
by multiplying by a constant and adding constants.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  refine ⟨by simp [OMA.S_mo_227735.L], ?_, ?_, ?_⟩
  · show HasDerivAt (fun s => a * x + b * y + s * max a b) (max a b) t
    exact (((hasDerivAt_id' (x := t)).mul_const (max a b)).const_add (a * x + b * y)).congr_deriv
      (one_mul _)
  · show HasDerivAt (fun s => a * s + b * y + t * max a b) a x
    exact ((((hasDerivAt_id' (x := x)).const_mul a).add_const (b * y)).add_const
      (t * max a b)).congr_deriv (mul_one _)
  · show HasDerivAt (fun s => a * x + b * s + t * max a b) b y
    exact ((((hasDerivAt_id' (x := y)).const_mul b).const_add (a * x)).add_const
      (t * max a b)).congr_deriv (mul_one _)
