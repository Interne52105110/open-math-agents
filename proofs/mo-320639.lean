import OMAStatements.S_mo_320639
import Mathlib

/-!
At a fixed height the three horizontal coordinates have equal squares.
Each of the last two is the first coordinate or its negative.
The four specified points are checked by rational arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro a b c y ha hb hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a ^ 2 = b ^ 2 by linarith) with h | h
    · exact Or.inl h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a ^ 2 = c ^ 2 by linarith) with k | k
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr (neg_injective (h.symm.trans k)))
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num
