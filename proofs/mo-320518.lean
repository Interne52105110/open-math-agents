import OMAStatements.S_mo_320518
import Mathlib

/-!
Bundle the matrix in the symplectic group and project its inverse identities.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_320518.main := by
  intro R _ n A J h B
  have ha := SymplecticGroup.mem_iff'.mpr h
  let a : symplecticGroup (Fin n) R := ⟨A, ha⟩
  refine ⟨SymplecticGroup.symplectic_det ha, ?_, ?_, SymplecticGroup.mem_iff.mp ha,
    SymplecticGroup.mem_iff'.mp (a⁻¹).property⟩
  · exact congrArg Subtype.val (inv_mul_cancel a)
  · exact congrArg Subtype.val (mul_inv_cancel a)
