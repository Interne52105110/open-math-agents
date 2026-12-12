import OMAStatements.S_mo_286455
import Mathlib

/-!
Part 1 is `Matrix.det_fromBlocks₁₁`. For part 2, with `S = D - C A' B`, the explicit inverse is
`fromBlocks (A' + A' B S' C A') (-(A' B S')) (-(S' C A')) S'`; each block of both products is
checked by hand, using `A A' = 1`, `A' A = 1`, `S S' = 1`, `S' S = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  refine ⟨fun R _ m n _ _ _ _ A B C D _ => Matrix.det_fromBlocks₁₁ A B C D, ?_⟩
  intro R _ m n _ _ _ _ A A' B C D S' hAA' hA'A hSS' hS'S
  simp only [Matrix.sub_mul, Matrix.mul_assoc] at hSS'
  simp only [Matrix.mul_sub, Matrix.mul_assoc] at hS'S
  have h21 : D * (S' * (C * A')) - C * (A' * (B * (S' * (C * A')))) = C * A' := by
    have h := congrArg (· * (C * A')) hSS'
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul] at h
    exact h
  have h12 : A' * (B * (S' * D)) - A' * (B * (S' * (C * (A' * B)))) = A' * B := by
    have h := congrArg ((A' * B) * ·) hS'S
    simp only [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one] at h
    exact h
  refine ⟨Matrix.fromBlocks (A' + A' * (B * (S' * (C * A')))) (-(A' * (B * S')))
    (-(S' * (C * A'))) S', ?_, ?_, Matrix.toBlocks_fromBlocks₂₂ _ _ _ _⟩
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_add, ← Matrix.mul_assoc A A', hAA', Matrix.one_mul, Matrix.mul_neg]
      abel
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc A A', hAA', Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.mul_add, Matrix.mul_neg]
      have e : C * A' + C * (A' * (B * (S' * (C * A')))) + -(D * (S' * (C * A'))) =
          C * A' - (D * (S' * (C * A')) - C * (A' * (B * (S' * (C * A'))))) := by abel
      rw [e, h21, sub_self]
    · rw [Matrix.mul_neg, neg_add_eq_sub, hSS']
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hA'A, Matrix.mul_one]
      abel
    · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
      have e : A' * B + A' * (B * (S' * (C * (A' * B)))) + -(A' * (B * (S' * D))) =
          A' * B - (A' * (B * (S' * D)) - A' * (B * (S' * (C * (A' * B))))) := by abel
      rw [e, h12, sub_self]
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, hA'A, Matrix.mul_one, neg_add_cancel]
    · simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [neg_add_eq_sub, hS'S]
