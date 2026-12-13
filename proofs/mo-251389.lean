import OMAStatements.S_mo_251389
import Mathlib

/-!
Apply the strict logarithm bound to q divided by p at each unequal coordinate.
The linear lower bounds sum to zero, with strictness if the distributions differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251389.main := by
  intro n p q hp hq sp sq
  by_cases h : p = q
  · subst q
    simp [OMA.S_mo_251389.klDiv, fun i => (hp i).ne']
  have strict (i : Fin n) (hne : p i ≠ q i) :
      p i - q i < p i * Real.log (p i / q i) := by
    have hl := Real.log_lt_sub_one_of_pos (div_pos (hq i) (hp i))
      (mt (div_eq_one_iff_eq (hp i).ne').mp (Ne.symm hne))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at hl
    have hm := mul_lt_mul_of_pos_left hl (hp i)
    rw [mul_sub (p i) (q i / p i), mul_div_cancel₀ _ (hp i).ne'] at hm
    rw [Real.log_div (hp i).ne' (hq i).ne']
    linarith
  have pos : 0 < OMA.S_mo_251389.klDiv p q := by
    calc
      0 = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, sp, sq, sub_self]
      _ < _ := by
        unfold OMA.S_mo_251389.klDiv
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hi : p i = q i
          · simp [hi, (hq i).ne']
          · exact (strict i hi).le
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact ⟨i, Finset.mem_univ _, strict i hi⟩
  exact ⟨pos.le, iff_of_false pos.ne' h⟩
