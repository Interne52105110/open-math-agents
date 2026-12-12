import OMAStatements.S_mo_104250
import Mathlib

/-!
Check the square on pure tensors, then use complex linearity twice.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_104250.main := by
  intro V _ _ J h Jc
  have sq : ∀ w : ℂ ⊗[ℝ] V, Jc (Jc w) = -w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => simp [Jc, h, TensorProduct.tmul_neg]
    | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
  refine ⟨sq, fun w => map_smul Jc _ w, fun w => ?_⟩
  rw [map_smul, sq, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
