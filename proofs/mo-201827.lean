import OMAStatements.S_mo_201827
import Mathlib

/-!
Both sides are linear inequalities once each absolute value is bounded by `le_abs_self` and
`neg_le_abs`: each direction follows from `abs_le` and `linarith`, using `0 ≤ t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := le_abs_self x
    have a2 := neg_le_abs (x - t)
    have h : |x - t / 2| ≤ 1 - t / 2 - s := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · intro h
    have b1 := le_abs_self (x - t / 2)
    have b2 := neg_le_abs (x - t / 2)
    have c1 : |x| ≤ 1 - s := abs_le.2 ⟨by linarith, by linarith⟩
    have c2 : |x - t| ≤ 1 - s := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
