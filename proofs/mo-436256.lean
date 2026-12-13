import OMAStatements.S_mo_436256
import Mathlib

/-!
Expand both squared norms into double sums. Orthogonality eliminates
the off-diagonal entries after averaging, and the diagonal signs square to one.
-/

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε he
  constructor
  · intro d hd
    have eq (a : Fin n → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
        ‖∑ i, a i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, ha,
          one_mul, real_inner_self_eq_norm_sq]
      · intro j _ hj
        rw [real_inner_smul_left, real_inner_smul_right, hd i j hj.symm, mul_zero, mul_zero]
      · simp
    exact ⟨eq ε he, (eq ε he).trans (by simpa using (eq (fun _ => 1) (by simp)).symm)⟩
  · intro m p d hd
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e (ω : Fin m) : p ω * ⟪ε i • d i ω, ε j • d j ω⟫ =
        ε i * ε j * (p ω * ⟪d i ω, d j ω⟫) := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [e, ← Finset.mul_sum]
    by_cases h : i = j
    · rw [h, ← sq, he, one_mul]
    · rw [hd i j h, mul_zero]
