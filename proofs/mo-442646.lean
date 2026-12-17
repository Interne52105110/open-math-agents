import OMAStatements.S_mo_442646
import Mathlib

/-!
Use the norm and scalar action laws for the involution.
The final identity is the C-star ring norm equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A _
  exact ⟨fun a => norm_star a, fun r a => star_smul r a, fun a => star_star a,
    fun _ => CStarRing.norm_star_mul_self⟩
