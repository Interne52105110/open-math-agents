import OMAStatements.S_mo_396320
import Mathlib

/-!
The roots form the kernel of the power homomorphism on a finite cyclic group.
Its order is the gcd of the group order and the exponent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396320.main := by
  intro F _ _
  refine ⟨inferInstance, fun n => ?_⟩
  change Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]
