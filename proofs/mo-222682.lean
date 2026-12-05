import OMAStatements.S_mo_222682
import Mathlib

/-!
If a + d = 0 then a d - b c = -(a^2 + b c) = -1, impossible. Otherwise b = c = 0, so a^2 = 1 and
a d = 1, which forces d = a and a = 1 or a = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases hs : a + d = 0
  · exfalso
    have h2' : (2 : ℂ) = 0 := by linear_combination -h1 - h5 + a * hs
    norm_num at h2'
  · have hb : b = 0 := (mul_eq_zero.1 h2).resolve_right hs
    have hc : c = 0 := (mul_eq_zero.1 h3).resolve_right hs
    subst hb hc
    have ha : a ^ 2 = 1 := by linear_combination h1
    have hd : d = a := by linear_combination (-d) * ha + a * h5
    subst hd
    have hf : (d - 1) * (d + 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.1 hf with h | h
    · left
      exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
    · right
      exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
