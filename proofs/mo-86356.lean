import OMAStatements.S_mo_86356
import Mathlib

/-!
Let `A = W⁻¹`, positive semidefinite with eigenvalues `0 ≤ λ i` summing to the trace `t`, so
`λ i ≤ t`. In the orthonormal eigenbasis `b`, `⟪b i, A v⟫ = λ i ⟪b i, v⟫` by symmetry, hence
`‖A v‖² = ∑ λ i² ⟪b i, v⟫² ≤ t² ‖v‖²`, and the operator norm is at most `t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_86356.main := by
  intro p W hW
  have hP : (W⁻¹).PosSemidef := hW.posSemidef.inv
  have hH := hP.1
  have htr : W⁻¹.trace = ∑ i, hH.eigenvalues i := hH.trace_eq_sum_eigenvalues
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hP.eigenvalues_nonneg
  have hle : ∀ i, hH.eigenvalues i ≤ W⁻¹.trace := fun i => by
    rw [htr]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have ht : 0 ≤ W⁻¹.trace := by
    rw [htr]
    exact Finset.sum_nonneg (fun j _ => hnn j)
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hTb : ∀ i, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ (hH.eigenvectorBasis i)
      = hH.eigenvalues i • hH.eigenvectorBasis i := fun i => by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact hH.mulVec_eigenvectorBasis i
  have key : ∀ i v, inner ℝ (hH.eigenvectorBasis i)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ v)
      = hH.eigenvalues i * inner ℝ (hH.eigenvectorBasis i) v := by
    intro i v
    have h1 : inner ℝ (hH.eigenvectorBasis i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ v)
        = inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ (hH.eigenvectorBasis i)) v :=
      (hS (hH.eigenvectorBasis i) v).symm
    rw [h1, hTb i, real_inner_smul_left]
  refine ContinuousLinearMap.opNorm_le_bound _ ht (fun v => ?_)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ v‖ ^ 2
      ≤ (W⁻¹.trace * ‖v‖) ^ 2 := by
    rw [← hH.eigenvectorBasis.sum_sq_inner_right (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ v),
      mul_pow, ← hH.eigenvectorBasis.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [key, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ht (norm_nonneg _)) hsq
