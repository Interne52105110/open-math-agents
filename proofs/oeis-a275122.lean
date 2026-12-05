import OMAStatements.S_oeis_a275122
import Mathlib

/-!
The statement is false at `k = 2`: layer `3` of the pyramid has exactly `25` odd entries, and a
bijection between `Fin 25` and `Fin (7 ^ depth)` would force `25 = 7 ^ depth`, which is
impossible (`7 ^ 0 = 1`, `7 ^ 1 = 7` and `7 ^ depth ≥ 49` for `depth ≥ 2`).
-/

open OMA.S_oeis_a275122 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) := by
  intro h
  obtain ⟨depth, e, -⟩ := h 2
  have hlen : (oddCells (2 ^ 2 - 1)).length = 25 := by decide
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin, hlen] at hc
  rcases depth with _ | _ | d
  · norm_num at hc
  · norm_num at hc
  · have h49 : 49 ≤ 7 ^ (d + 1 + 1) :=
      calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ (d + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← hc] at h49
    exact absurd h49 (by norm_num)
