import OMAStatements.S_mo_390480
import Mathlib

/-!
By Fermat, g^(p-1) is 1 mod p, so g^(n+(p-1)) and g^n have the same residue mod p,
hence the two values of the sequence coincide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hc : g.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hg)
  have h1 := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).mul_left (g ^ n)
  rw [mul_one, ← pow_add] at h1
  have h2 : g ^ (n + (p - 1)) % p = g ^ n % p := h1
  unfold OMA.S_mo_390480.a
  rw [h2]
