import OMAStatements.S_mo_265780
import Mathlib

/-!
The map d ↦ (d, n / d) embeds the divisors of n onto the divisor antidiagonal
(Nat.map_div_right_divisors), so both finsets have the same cardinality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n _
  rw [← Nat.map_div_right_divisors, Finset.card_map]
