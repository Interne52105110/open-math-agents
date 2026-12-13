import OMAStatements.S_mo_401171
import Mathlib

/-!
Expand integer powers of products and interchange the two finite products.
The inverse matrix then acts by the inverse function.
-/

open OMA.S_mo_401171 in
theorem OMA.solution : type_of% @OMA.S_mo_401171.main := by
  intro A _ n
  have one (v : Fin n → A) : matAct 1 v = v := by
    funext i
    simp [matAct, Matrix.one_apply, apply_ite]
  have sum (x : A) (f : Fin n → ℤ) (s : Finset (Fin n)) :
      x ^ (∑ j ∈ s, f j) = ∏ j ∈ s, x ^ f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  have mul (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A) :
      matAct (M * N) v = matAct M (matAct N v) := by
    funext i
    simp only [matAct, Matrix.mul_apply, sum, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro l _
    rw [mul_comm]
  refine ⟨one, mul, ?_, ?_, ?_⟩
  · intro M v w
    funext i
    simp [matAct, mul_zpow, Finset.prod_mul_distrib]
  · intro M
    have li (P : Matrix.SpecialLinearGroup (Fin n) ℤ) :
        Function.LeftInverse (matAct (A := A) (P⁻¹).val) (matAct P.val) := by
      intro v
      rw [← mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one]
    exact ⟨(li M).injective, (show Function.RightInverse (matAct (A := A) (M⁻¹).val)
      (matAct M.val) from by intro v; simpa only [inv_inv] using li M⁻¹ v).surjective⟩
  · intro B M v hv i
    exact B.prod_mem fun j _ => B.zpow_mem (hv j) _
