import OMAStatements.S_mo_262346
import Mathlib

/-!
R is a principal-type submatrix of the q × q identity: it is positive semidefinite since the
identity is, its rank is at most the rank of the identity (at most q), its diagonal entries are
1 and its entries between different blocks are 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  refine ⟨Matrix.PosSemidef.one.submatrix block, ?_, ?_, ?_⟩
  · exact (Matrix.rank_submatrix_le _ block block).trans (Matrix.rank_le_height _)
  · intro i
    exact Matrix.one_apply_eq (block i)
  · intro i j hij
    exact Matrix.one_apply_ne hij
