import OMAStatements.S_arxiv_2202_13259
import Mathlib

/-!
Take the Kronecker products of the two families. The Kronecker product of unitary matrices is
unitary, and the cross Gram matrix of two Kronecker products is the Kronecker product of the cross
Gram matrices, so each entry has modulus the product of the two inverse square roots, which is
the inverse square root of the product of the dimensions.
-/

open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k hV hW
  obtain ⟨U, hU⟩ := hV
  obtain ⟨U', hU'⟩ := hW
  unfold OMA.S_arxiv_2202_13259.UnbiasedFamily at hU hU'
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hU1', hU2'⟩ := hU'
  refine ⟨fun i => U i ⊗ₖ U' i, ?_⟩
  unfold OMA.S_arxiv_2202_13259.UnbiasedFamily
  refine ⟨fun i => Matrix.kronecker_mem_unitary (hU1 i) (hU1' i), ?_⟩
  rintro i j hij ⟨a, a'⟩ ⟨b, b'⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply,
    norm_mul, hU2 i j hij a b, hU2' i j hij a' b', Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg (Fintype.card V)), one_div_mul_one_div]
