import OMAStatements.S_mo_99352
import Mathlib

/-!
The defect flag imposes no condition on the cones.
Take a full discriminant with an empty list of cones.
-/

open OMA.S_mo_99352 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99352.main) := by
  intro h
  let D : DiscriminantData 0 := ⟨Set.univ, [], True⟩
  obtain ⟨c, hc, _⟩ := h.2.2 0 D trivial (Set.mem_univ (0 : Fin 0 → ℚ))
  exact List.not_mem_nil hc
