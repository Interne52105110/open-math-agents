import OMAStatements.S_mo_482141
import Mathlib

/-!
Factor the octic using the two signs of a square root.
The exceptional denominator gives the nonzero value sixteen.
-/

open OMA.S_mo_482141  in
theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  intro α ha
  have fac (c k t : ℂ) (h : t ^ 2 * (k ^ 2 - 1) = k ^ 2) :
      octic c k = (k ^ 2 - 1) ^ 4 *
        (hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t)) := by
    symm
    calc
      _ = 16 * (t ^ 2 * (k ^ 2 - 1) + (k ^ 2 - 1)) ^ 4 -
          α ^ 4 * c ^ 4 * (t ^ 2 * (k ^ 2 - 1)) * (k ^ 2 - 1) *
          (t ^ 2 * (k ^ 2 - 1) - (k ^ 2 - 1)) ^ 2 := by
            unfold hermiteQuartic
            ring
      _ = _ := by rw [h, ha]; unfold octic; ring
  refine ⟨?_, ?_, fac, ?_⟩
  · intro a b d k hd hk had hb
    have e : 1 / d ^ 8 = 1 + b ^ 8 := by linear_combination hb
    rw [div_eq_iff (pow_ne_zero _ hd)] at e
    linear_combination -e - (1 + b ^ 8) * (hk + had)
  · intro c y
    rw [mul_pow, pow_succ α 4, ha]
    ring
  · intro c k
    constructor
    · intro ho
      have hn : k ^ 2 - 1 ≠ 0 := by
        intro h
        have e := sub_eq_zero.mp h
        unfold octic at ho
        rw [show k ^ 8 = (k ^ 2) ^ 4 by ring, show k ^ 6 = (k ^ 2) ^ 3 by ring,
          show k ^ 4 = (k ^ 2) ^ 2 by ring, e] at ho
        have bad : (16 : ℂ) = 0 := by linear_combination ho
        norm_num at bad
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (k ^ 2 / (k ^ 2 - 1)) zero_lt_two
      have h := (eq_div_iff hn).mp ht
      rw [fac c k t h] at ho
      rcases mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left (pow_ne_zero _ hn)) with h₁ | h₂
      · exact ⟨t, h, h₁⟩
      · exact ⟨-t, by rw [neg_sq]; exact h, h₂⟩
    · rintro ⟨t, ht, he⟩
      rw [fac c k t ht, he, zero_mul, mul_zero]
