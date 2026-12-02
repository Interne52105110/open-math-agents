import OMAStatements.S_mo_383132
import Mathlib

/-!
The pooled eigenvalues are positive, being either an eigenvalue of the positive definite matrix
or an average of such, so the diagonal matrix they form is positive definite, and conjugating
by the unitary matrix of eigenvectors preserves positive definiteness. By the spectral theorem
the original matrix is the same conjugate of the diagonal matrix of its eigenvalues. Hence
the square of the difference is the conjugate of a diagonal matrix of squared differences, and
the trace is invariant under unitary conjugation.
-/

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs h U d B
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    show 0 < OMA.S_mo_383132.pooled s h.eigenvalues i
    unfold OMA.S_mo_383132.pooled
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      exact div_pos (Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs)
        (by exact_mod_cast hs.card_pos)
    · rw [if_neg hi]
      exact hA.eigenvalues_pos i
  refine ⟨?_, ?_, ?_⟩
  · show (conjStarAlgAut ℝ _ U (diagonal d)).PosDef
    rw [conjStarAlgAut_apply]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).2
      (Matrix.posDef_diagonal_iff.2 hd_pos)
  · intro i hi j hj
    show OMA.S_mo_383132.pooled s h.eigenvalues i = OMA.S_mo_383132.pooled s h.eigenvalues j
    unfold OMA.S_mo_383132.pooled
    rw [if_pos hi, if_pos hj]
  · have hAeq : A = conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) := h.spectral_theorem
    have hBA : B - A = conjStarAlgAut ℝ _ U (diagonal fun i => d i - h.eigenvalues i) :=
      calc B - A = conjStarAlgAut ℝ _ U (diagonal d) -
            conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) :=
          congrArg (fun M => conjStarAlgAut ℝ _ U (diagonal d) - M) hAeq
        _ = conjStarAlgAut ℝ _ U (diagonal d - diagonal h.eigenvalues) :=
          (map_sub _ _ _).symm
        _ = conjStarAlgAut ℝ _ U (diagonal fun i => d i - h.eigenvalues i) := by
          rw [Matrix.diagonal_sub]
    have hsq : (B - A) * (B - A) = conjStarAlgAut ℝ _ U
        (diagonal fun i => (d i - h.eigenvalues i) * (d i - h.eigenvalues i)) := by
      rw [hBA, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [hsq, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
