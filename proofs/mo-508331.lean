import OMAStatements.S_mo_508331
import Mathlib

/-!
Closedness supplies completeness of the subspace. The orthogonal projection
has the required properties and the residual determines it uniquely.
-/

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H _ _ _ V hV
  let _ : CompleteSpace V := hV.completeSpace_coe
  refine ⟨V.orthogonalProjectionOnto, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact V.inner_orthogonalProjectionOnto_eq_of_mem_right v u
  · intro Q hQ
    funext u
    apply Subtype.ext
    symm
    apply V.eq_starProjection_of_mem_of_inner_eq_zero (Q u).property
    intro w hw
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (hQ u ⟨w, hw⟩).symm
  · intro u
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self _
  · intro u
    exact V.norm_starProjection_apply_le u
  · intro u w
    exact V.inner_starProjection_left_eq_right u w
