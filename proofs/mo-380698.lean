import OMAStatements.S_mo_380698
import Mathlib

/-!
Swapping twice is the identity; a pair is fixed by the swap iff its coordinates agree;
the diagonal map `x ↦ (x, x)` is a homeomorphism onto the diagonal, with inverse the first projection.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => Prod.swap_swap p, fun p => ⟨fun h => (Prod.ext_iff.1 h).2,
    fun h => Prod.ext h.symm h⟩, ⟨?_⟩⟩
  exact
    { toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.prop)
      continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
