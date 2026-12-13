import OMAStatements.S_mo_478267
import Mathlib

/-!
Swap summation indices to show orthogonality. Test the converses on sums
and differences of matrix units, then recover both parts by halving.
-/

open OMA.S_mo_478267 in
theorem OMA.solution : type_of% @OMA.S_mo_478267.main := by
  intro K _ h2 n
  unfold isSymm isSkewSymm
  have orth (A B : Matrix (Fin n) (Fin n) K) (ha : A.transpose = -A)
      (hb : B.transpose = B) : frobPairing A B = 0 := by
    have e : frobPairing A B = frobPairing A.transpose B.transpose := by
      unfold frobPairing
      exact Finset.sum_comm
    rw [ha, hb] at e
    have hn : frobPairing (-A) B = -frobPairing A B := by
      simp [frobPairing, Finset.sum_neg_distrib]
    rw [hn] at e
    exact (mul_eq_zero.mp (show 2 * frobPairing A B = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e )).resolve_left h2
  refine ⟨?_, ?_, ?_⟩
  · intro B
    refine ⟨fun hb A ha => orth A B ha hb, ?_⟩
    intro h
    ext i j
    have e := h (Matrix.single j i 1 - Matrix.single i j 1)
      (by simp [Matrix.transpose_sub])
    simp [frobPairing, Matrix.single_apply, ite_and, sub_mul, Finset.sum_sub_distrib] at e
    exact sub_eq_zero.mp e
  · intro A
    refine ⟨fun ha B hb => orth A B ha hb, ?_⟩
    intro h
    ext i j
    have e := h (Matrix.single j i 1 + Matrix.single i j 1)
      (by simp [Matrix.transpose_add, add_comm])
    simp [frobPairing, Matrix.single_apply, ite_and, mul_add, Finset.sum_add_distrib] at e
    exact eq_neg_of_add_eq_zero_left e
  · intro M
    refine ⟨((2 : K)⁻¹ • (M - M.transpose), (2 : K)⁻¹ • (M + M.transpose)), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.transpose_sub, ← smul_neg]
      · simp [Matrix.transpose_add, add_comm]
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        field_simp
        ring
    · rintro ⟨A,B⟩ ⟨ha,hb,he⟩
      change A.transpose = -A at ha
      change B.transpose = B at hb
      change A + B = M at he
      subst M
      apply Prod.ext <;> ext i j <;>
        simp only [Matrix.transpose_add, ha, hb, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul] <;> field_simp <;> ring
