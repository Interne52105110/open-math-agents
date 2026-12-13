import OMAStatements.S_mo_506997
import Mathlib

/-!
The two extensions each double the order of the alternating group, giving 240.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ, ψ, h⟩
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [SemidirectProduct.card, SemidirectProduct.card, nat_card_alternatingGroup, hc] at h
  norm_num [Nat.card_eq_fintype_card, Nat.factorial] at h
