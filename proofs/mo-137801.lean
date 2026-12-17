import OMAStatements.S_mo_137801
import Mathlib

/-!
Apply monotonicity to both projections of the intersection, then use the union formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137801.main := by
  intro X _ s t
  exact ⟨le_min (dimH_mono Set.inter_subset_left) (dimH_mono Set.inter_subset_right),
    dimH_union s t⟩
