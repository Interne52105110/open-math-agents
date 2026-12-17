import OMAStatements.S_mo_234091
import Mathlib

/-!
At degree one take r equal to negative four and a equal to one half.
The recurrence holds at the three relevant indices but the coefficients differ.
-/

open OMA.S_mo_234091 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234091.main) := by
  intro h
  let f : ℤ →₀ ℂ := Finsupp.single (-1) 1 + Finsupp.single 1 (-1 / 4)
  have hf (k : ℤ) : f k = (if -1 = k then 1 else 0) +
      (if 1 = k then -1 / 4 else 0) := by
    simp only [f, Finsupp.add_apply, Finsupp.single_apply]
  have hr (m : ℕ) (hm : 0 < m) : (-4 : ℂ) ^ m ≠ 1 := by
    intro he
    have hh := congrArg norm he
    rw [norm_pow, norm_neg, norm_one] at hh
    exact (one_lt_pow₀ (show 1 < ‖(4 : ℂ)‖ by norm_num) hm.ne').ne' hh
  have he : IsNegativeE 1 (-4) (1 / 2) f := by
    refine ⟨by norm_num [hf], ?_, ?_⟩
    · intro j hj
      rw [lt_abs] at hj
      rw [hf, if_neg (by omega), if_neg (by omega), add_zero]
    · intro j
      by_cases hj : j = -1 ∨ j = 1 ∨ j = 3
      · rcases hj with rfl | rfl | rfl <;> norm_num [hf]
      · have hz (k : ℤ) (hk : k ≠ -1) (hk' : k ≠ 1) : f k = 0 := by
          rw [hf, if_neg hk.symm, if_neg hk'.symm, add_zero]
        dsimp only
        rw [hz (-(j - 2)) (by omega) (by omega), hz (-j) (by omega) (by omega),
          hz (2 - j) (by omega) (by omega), hz j (by omega) (by omega)]
        ring
  have hh := (h.2 1 (-4) (1 / 2) (by decide) (by norm_num) hr (by norm_num) f he).2 1
  norm_num [hf] at hh
