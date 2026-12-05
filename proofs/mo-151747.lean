import OMAStatements.S_mo_151747
import Mathlib

/-!
Both sides are finite sums. We unfold them, write b = c + 3/2, clear the
denominators (all nonzero by hypothesis) and check the polynomial identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  have hc : c = b - 3/2 := rfl
  clear_value c
  have hb : b = c + 3/2 := by rw [hc]; ring
  subst hb
  simp [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.factorial]
  field_simp
  ring
