import OMAStatements.S_mo_430561
import Mathlib

/-!
An injective map `ZMod (p ^ n) → ZMod p` would give `p ^ n ≤ p` by counting, but `p ^ n ≥ p ^ 2 > p`
for a prime `p` and `n > 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  rintro p n hp hn ⟨f, hf⟩
  have hp2 := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_zmod, Nat.card_zmod] at h
  have h2 : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  nlinarith
