import OMAStatements.S_mse_3131506
import Mathlib

/-!
Choose the larger summand, using the lower bound of two on the
other summand. In the second part the prime r cannot lie inside
the gap, so q is at most r. Multiply the resulting bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    rcases le_total a b with h | h
    · refine ⟨b, hb, by omega, by omega, ?_⟩
      intro hn
      have hne : n ≠ b := fun e => hn (e.symm ▸ hb)
      omega
    · refine ⟨a, ha, by omega, by omega, ?_⟩
      intro hn
      have hne : n ≠ a := fun e => hn (e.symm ▸ ha)
      omega
  · intro n p q r hn hp hpl hrl hr hprime hgap
    have hqr : q ≤ r := le_of_not_gt fun h => hgap r (lt_trans hpl hrl) h hprime
    calc
      q * n ^ 2 < (n + 2) ^ 2 * n ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hqr hr) (by positivity)
      _ = n ^ 2 * (n + 2) ^ 2 := Nat.mul_comm _ _
      _ ≤ p * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hp
