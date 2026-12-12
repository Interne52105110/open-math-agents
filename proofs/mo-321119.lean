import OMAStatements.S_mo_321119
import Mathlib

/-!
The image and kernel in the dual sequence are annihilators of equal subspaces.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321119.main := by
  intro k S A Q _ _ _ _ _ _ _ f g hf hg h
  refine ⟨LinearMap.dualMap_injective_of_surjective hg,
    LinearMap.dualMap_surjective_of_injective hf, ?_⟩
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, h]
