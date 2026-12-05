import OMAStatements.S_mo_472989
import Mathlib

/-!
The block matrix has zero upper-right block, so for an eigenvector w of the symmetric block B the
vector (0, w) is an eigenvector of A with the same eigenvalue. Take an orthonormal eigenbasis of B.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 ⇑(hB.eigenvectorBasis i), ?_, ?_⟩
  · intro i
    have h := hB.mulVec_eigenvectorBasis i
    ext k
    cases k with
    | inl u => simp [A, fromBlocks_mulVec]
    | inr k => simp [A, fromBlocks_mulVec, h]
  · intro i j
    have ho := (orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add]
    exact ho
