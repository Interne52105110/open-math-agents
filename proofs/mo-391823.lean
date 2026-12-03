import OMAStatements.S_mo_391823
import Mathlib

/-!
Let A be the matrix whose rows are the basis vectors. Its determinant is nonzero since the rows
are linearly independent. By Cramer's rule, replacing row l of A by a vector v multiplies the
determinant by the l-th coordinate of v in the basis. The evaluation of the skew at w is, by
linearity of the coordinate map, the l-th coordinate of the replacement vector, which gives the
formula; the other two claims are the special cases of unit weights and of the profile ones N.
-/

open OMA.S_mo_391823 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_391823.main := by
  intro m d Z f V l
  have hD : (rows Z).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h0
    have hs : ∑ i, w i • Z i = 0 := by
      funext j
      have := congrFun hw j
      simpa [Matrix.vecMul, dotProduct, rows, Finset.sum_apply] using this
    exact hw0 (funext (Fintype.linearIndependent_iff.1 Z.linearIndependent w hs))
  have hC : ∀ v : Profile (m+d), ((rows Z).updateRow l v).det = (rows Z).det * Z.repr v l := by
    intro v
    have hv : v = (rows Z)ᵀ *ᵥ (fun i => Z.repr v i : Nat.Partition (m+d) → ℚ) := by
      funext j
      have h1 := congrFun (Z.sum_repr v) j
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rows]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.det_transpose]
    rfl
  have hE : ∀ w : Profile d, evaluation (skew Z f V l) w = Z.repr (replacement f V w) l := by
    intro w
    simp only [evaluation, skew, replacement, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun t _ => ?_)
    ring
  have h2 : ∀ w : Profile d, evaluation (skew Z f V l) w =
      ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det := by
    intro w
    rw [hE, hC, mul_div_cancel_left₀ _ hD]
  refine ⟨hD, h2, ?_, fun N => h2 (ones N)⟩
  intro t
  rw [← h2]
  simp only [evaluation, unitWeight, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
