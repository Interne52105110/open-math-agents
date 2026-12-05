import OMAStatements.S_mo_263439
import Mathlib

/-!
A compact set is bounded, so its elements have norm at most some C; every power of an element
of the submonoid lies in the submonoid, hence has norm at most C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hS.isBounded
  exact ⟨C, fun x hx n => hC _ (S.pow_mem hx n)⟩
