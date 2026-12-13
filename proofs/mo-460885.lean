import OMAStatements.S_mo_460885
import Mathlib

/-!
Use the lax monoidal structure of the right adjoint to transport monoid objects twice.
-/

open CategoryTheory CategoryTheory.Obj in
theorem OMA.solution : type_of% @OMA.S_mo_460885.main := by
  intro C D _ _ _ _ L R adj _
  let _ : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  refine ⟨⟨inferInstance⟩, ?_, ⟨inferInstance⟩⟩
  intro X _
  exact ⟨inferInstance⟩
