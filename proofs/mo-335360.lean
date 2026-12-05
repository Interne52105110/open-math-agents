import OMAStatements.S_mo_335360
import Mathlib

/-! The elements with `g ^ n = 1` are the kernel of the `n`-th power map, whose cardinality in a
finite cyclic group is `gcd (card G) n`, equal to `n` when `n` divides the order. -/

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n h
  have e : Nat.card {g : G // g ^ n = 1} = Nat.card (powMonoidHom n : G →* G).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]))
  rw [e, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right h]
