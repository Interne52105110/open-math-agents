import OMAStatements.S_mo_481486
import Mathlib

/-!
The diagonal entries of the Gram matrix control each coordinate.
The fiber is closed inside a compact box. Right multiplication implements the change of basis.
-/

open OMA.S_mo_481486 in
theorem OMA.solution : type_of% @OMA.S_mo_481486.main := by
  intro n p C
  have tr (X : Matrix (Fin n) (Fin p) ℝ) (h : X ∈ stiefelC n p C) :
      ∑ i, ∑ j, (X i j)^2 = C.trace := by
    change X.transpose * X = C at h
    rw [← h, Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine ⟨tr, ?_, ?_⟩
  · let r := C.trace + 1
    have hc : IsCompact {X : Fin n → Fin p → ℝ | ∀ i j, X i j ∈ Set.Icc (-r) r} :=
      isCompact_pi_infinite (s := fun _ : Fin n =>
        {x : Fin p → ℝ | ∀ j, x j ∈ Set.Icc (-r) r}) fun _ =>
          isCompact_pi_infinite (s := fun _ : Fin p => Set.Icc (-r) r) fun _ => isCompact_Icc
    have closed : IsClosed (stiefelC n p C) :=
      isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    apply IsCompact.of_isClosed_subset hc closed
    intro X hx i j
    have b : X i j ^ 2 ≤ C.trace := by
      rw [← tr X hx]
      exact (Finset.single_le_sum (f := fun k => X i k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l => ∑ k, X l k ^ 2)
          (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i))
    change -(C.trace + 1) ≤ X i j ∧ X i j ≤ C.trace + 1
    constructor <;> nlinarith [sq_nonneg (X i j - 1), sq_nonneg (X i j + 1), sq_nonneg (X i j)]
  · intro B D h h' he
    have mul (X : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
        (X * A).transpose * (X * A) = A.transpose * (X.transpose * X) * A := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have forward (X : stiefelC n p 1) : X.val * B ∈ stiefelC n p C := by
      change (X.val * B).transpose * (X.val * B) = C
      rw [mul, show X.val.transpose * X.val = 1 from X.property, Matrix.mul_one, he]
    have backward (X : stiefelC n p C) : X.val * D ∈ stiefelC n p 1 := by
      change (X.val * D).transpose * (X.val * D) = 1
      rw [mul, show X.val.transpose * X.val = C from X.property, he,
        Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one, ← Matrix.transpose_mul, h,
        Matrix.transpose_one]
    refine ⟨{
      toFun := fun X => ⟨X.1 * B, forward X⟩
      invFun := fun X => ⟨X.1 * D, backward X⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (continuous_subtype_val.matrix_mul continuous_const).subtype_mk forward
      continuous_invFun := (continuous_subtype_val.matrix_mul continuous_const).subtype_mk backward }⟩
    · intro X
      exact Subtype.ext (show X.val * B * D = X.val by rw [Matrix.mul_assoc, h, Matrix.mul_one])
    · intro X
      exact Subtype.ext (show X.val * D * B = X.val by
        rw [Matrix.mul_assoc, h', Matrix.mul_one])
