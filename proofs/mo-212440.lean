import OMAStatements.S_mo_212440
import Mathlib

/-!
Use additive preimages under left and right multiplication to reduce both suprema to homogeneous terms.
-/

open OMA.S_mo_212440 in
theorem OMA.solution : type_of% @OMA.S_mo_212440.main := by
  intro H _ F _
  have mul (i j : ℕ) (x y : H) (hx : x ∈ shiftedDiag F i) (hy : y ∈ shiftedDiag F j) :
      x * y ∈ shiftedDiag F (i + j) := by
    suffices h : shiftedDiag F i ≤ (shiftedDiag F (i+j)).comap (AddMonoidHom.mulRight y)
      from h hx
    refine iSup_le fun p a ha => ?_
    suffices h : shiftedDiag F j ≤ (shiftedDiag F (i+j)).comap (AddMonoidHom.mulLeft a)
      from h hy
    refine iSup_le fun q b hb => ?_
    change a * b ∈ shiftedDiag F (i+j)
    have hab := SetLike.mul_mem_graded ha hb
    change a * b ∈ F (p+q, p+i+(q+j)) at hab
    rw [show p+i+(q+j) = p+q+(i+j) by omega] at hab
    exact (le_iSup (fun r => F (r, r+(i+j))) (p+q)) hab
  refine ⟨mul, ?_, ?_⟩
  · exact ⟨{ shiftedDiag F 0 with
               one_mem' := (le_iSup (fun r => F (r, r+0)) 0) (SetLike.one_mem_graded F)
               mul_mem' := fun ha hb => mul 0 0 _ _ ha hb }, rfl⟩
  · intro j a x ha hx
    exact ⟨by simpa using mul 0 j a x ha hx, mul j 0 x a hx ha⟩
