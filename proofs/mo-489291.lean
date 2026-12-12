import OMAStatements.S_mo_489291
import Mathlib

/-!
Pull back ordinal well-foundedness along f. Antisymmetry identifies the fibers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489291.main := by
  intro α f
  unfold OMA.S_mo_489291.prele OMA.S_mo_489291.prelt
  refine ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_total _ _,
    InvImage.wf f wellFounded_lt, fun _ _ => lt_iff_le_not_ge, ?_⟩
  exact ⟨fun h _ _ e => h _ _ e.le e.ge, fun h _ _ a b => h (le_antisymm a b)⟩
