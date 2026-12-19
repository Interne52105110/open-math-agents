import OMAStatements.S_mo_470556
import Mathlib

/-!
Completing the square bounds c by zero. Conjugation keeps the underlying sheaf unchanged.
-/

open OMA.S_mo_470556 in
theorem OMA.solution : type_of% @OMA.S_mo_470556.main := by
  constructor
  · rintro ⟨a,b,c,d,h,rfl,e⟩
    have hs : (3*a+c)^2 + 18*c^2 = 9 := by linear_combination 9*h + c*e
    have hc : c = 0 := by
      by_contra hn
      have : 1 ≤ c^2 := by
        rcases lt_or_gt_of_ne hn with hl|hl
        · nlinarith [show c ≤ -1 by omega]
        · nlinarith [show 1 ≤ c by omega]
      nlinarith [sq_nonneg (3*a+c)]
    subst c
    have ha : a = 1 ∨ a = -1 := by
      have : (a-1)*(a+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with hh|hh <;> omega
    omega
  · intro C _ J _ _ X
    refine ⟨?_, ⟨CategoryTheory.Equivalence.refl⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩
    intro U
    show X.scalar U (starRingEnd ℂ Complex.I) = _
    rw [Complex.conj_I, map_neg]
