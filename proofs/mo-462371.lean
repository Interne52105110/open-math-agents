import OMAStatements.S_mo_462371
import Mathlib

/-!
Map and preimage are inverse on submodules containing the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π h
  refine ⟨{
    toFun := fun S => ⟨S.comap π, π.ker_le_comap⟩
    invFun := fun L => L.val.map π
    left_inv := Submodule.map_comap_eq_of_surjective h
    right_inv := fun L => Subtype.ext ((Submodule.comap_map_eq π L.val).trans
      (sup_eq_left.mpr L.property))
    map_rel_iff' := Submodule.comap_le_comap_iff_of_surjective h
  }, fun _ => rfl, fun _ => rfl⟩
