import OMAStatements.S_mo_136580
import Mathlib

/-!
Split off the two chips at the firing site, use additivity of both statistics, then sum the four possible changes.
-/

open OMA.S_mo_136580 in
theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  have ta (u v : ℤ →₀ ℕ) : totalChips (u+v) = totalChips u + totalChips v :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have ma (u v : ℤ →₀ ℕ) : secondMoment (u+v) = secondMoment u + secondMoment v :=
    Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])
  have ts (y : ℤ) (n : ℕ) : totalChips (Finsupp.single y n) = n :=
    Finsupp.sum_single_index rfl
  have ms (y : ℤ) (n : ℕ) : secondMoment (Finsupp.single y n) = (n : ℤ) * y^2 :=
    Finsupp.sum_single_index (by simp)
  have he := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)
  have ht := congrArg totalChips he
  have hm := congrArg secondMoment he
  rw [ta, ts] at ht
  rw [ma, ms] at hm
  constructor
  · intro a b ha hb
    simp only [fire, ta, ts, ma, ms]
    constructor
    · omega
    · rw [← hm]
      push_cast
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring
  · simp only [fire, ma, ms]
    rw [← hm]
    push_cast
    ring
