import OMAStatements.S_mo_497319
import Mathlib

/-!
Use infinite cardinal arithmetic above aleph zero. For finite cardinals reduce to natural numbers and use injectivity of positive powers.
-/

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  by_cases ha : ℵ₀ ≤ a
  · exact ⟨iff_of_true (Cardinal.add_eq_self ha) (.inr ha),
      iff_of_true (power_self_eq ha).symm (.inr (.inr ha))⟩
  obtain ⟨n, rfl⟩ := lt_aleph0.mp (lt_of_not_ge ha)
  rw [or_iff_left ha, or_iff_left ha, power_natCast, power_natCast]
  constructor
  · rw [← Nat.cast_add, Nat.cast_inj, Nat.cast_eq_zero]
    omega
  · by_cases hn : n = 0
    · simp [hn]
    constructor
    · intro he
      have hh : 2 ^ n = n ^ n := by exact_mod_cast he
      have e : 2 = n := Nat.pow_left_injective hn hh
      right
      exact_mod_cast e.symm
    · rintro (hz | he)
      · exact (hn (Nat.cast_eq_zero.mp hz)).elim
      · rw [he]
