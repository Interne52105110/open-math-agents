import OMAStatements.S_mo_93151
import Mathlib

/-!
The equalizer is closed. In a compact space it is compact, hence finite when discrete.
-/

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have h : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  exact ⟨h, fun _ => h.isCompact, fun _ hd =>
    h.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr hd)⟩
