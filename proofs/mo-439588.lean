import OMAStatements.S_mo_439588
import Mathlib

/-!
Index the aleph sequence by the order types of the initial segments.
Conversely, pull back well-foundedness of the cardinals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439588.main := by
  intro I _
  constructor
  · intro h
    let _ : IsWellOrder I (· < ·) := { wf := h }
    refine ⟨fun i => (Cardinal.aleph (Ordinal.typein (· < ·) i)).out, ?_⟩
    intro i j hij
    rw [Cardinal.mk_out, Cardinal.mk_out, Cardinal.aleph_lt_aleph,
      Ordinal.typein_lt_typein]
    exact hij
  · rintro ⟨X, h⟩
    exact (InvImage.wf (fun i => Cardinal.mk (X i)) wellFounded_lt).mono
      (fun i j hij => h i j hij)
