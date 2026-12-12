import OMAStatements.S_mo_477352
import Mathlib

/-!
Translate and reflect the exponential integral to the positive half-line.
Symmetry expresses the matrix entry as a sum of squares with a distinguished term.
-/

open OMA.S_mo_477352 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_477352.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro l y hl
    have hs := Real.sqrt_pos.mpr hl
    constructor
    · simp [resolventKernel1D]
    · unfold resolventKernel1D
      rw [integral_const_mul,
        integral_sub_left_eq_self (fun t : ℝ => Real.exp (-Real.sqrt l * |t|)) volume y,
        integral_comp_abs (f := fun t => Real.exp (-Real.sqrt l * t)),
        integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
      rw [mul_zero, Real.exp_zero]
      field_simp
      nlinarith [Real.sq_sqrt hl.le]
  · intro n T i h
    have hs (j : Fin n) : T j i = T i j := congrArg (fun M => M i j) h
    have e : (T * T) i i = (T i i)^2 + ∑ j ∈ Finset.univ.erase i, (T i j)^2 := by
      rw [Matrix.mul_apply]
      simp_rw [hs, ← sq]
      exact (Finset.add_sum_erase _ (fun j => (T i j)^2) (Finset.mem_univ i)).symm
    refine ⟨e, ?_⟩
    rw [e, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (T i j))]
    simp
  · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
