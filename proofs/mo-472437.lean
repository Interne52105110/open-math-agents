import OMAStatements.S_mo_472437
import Mathlib

/-!
The statement fails for `n = 0`: every condition on a preference over `Fin 0` holds vacuously,
and the loss is an empty sum, equal to `0`, so no positive constant can bound it from below.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  have hp : OMA.S_mo_472437.IsPreference (inferInstance : PartialOrder (Fin 0))
      (fun i _ => i.elim0) := by
    unfold OMA.S_mo_472437.IsPreference
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  obtain ⟨c, hc, hle⟩ := h 0 inferInstance (fun i _ => i.elim0) hp
  have h0 : c ≤ 0 :=
    (hle (fun i => i.elim0)).trans (le_of_eq (Finset.sum_eq_zero fun i _ => i.elim0))
  linarith
