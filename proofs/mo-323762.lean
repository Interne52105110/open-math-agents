import OMAStatements.S_mo_323762
import Mathlib

/-!
The commutator has degree w, so its degree zero component vanishes. The unit has degree zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, _, _, x, d, A, _, w, he, hx, hd, hw⟩
  have h : (1 : W) ∈ A w := by
    rw [← he]
    exact (A w).sub_mem (by simpa using SetLike.GradedMul.mul_mem hd hx)
      (by simpa using SetLike.GradedMul.mul_mem hx hd)
  have h0 : (1 : W) ∈ A 0 := SetLike.GradedOne.one_mem
  exact one_ne_zero ((DirectSum.decompose_of_mem_same A h0).symm.trans
    (DirectSum.decompose_of_mem_ne A h hw))
