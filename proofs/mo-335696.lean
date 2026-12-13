import OMAStatements.S_mo_335696
import Mathlib

/-!
The coordinate perpendicular to the normal has fixed square.
Two of the three coordinates agree, and the change of coordinates is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x y u v s t hab h₁ h₂ h₃ e₁ e₂ e₃
  have hn : a^2 + b^2 ≠ 0 := by
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have inj (i j k l : ℝ) (p : a*i+b*j=c) (q : a*k+b*l=c)
      (h : b*i-a*j=b*k-a*l) : i=k ∧ j=l := by
    constructor
    · apply mul_left_cancel₀ hn
      linear_combination a * p - a * q + b * h
    · apply mul_left_cancel₀ hn
      linear_combination b * p - b * q - a * h
  have sq (i j : ℝ) (p : a*i+b*j=c) (q : i^2+j^2=r^2) :
      (b*i-a*j)^2 = (a^2+b^2)*r^2-c^2 := by
    linear_combination (a^2+b^2) * q - (a*i+b*j+c) * p
  have hx := sq x y h₁ e₁
  have hu := sq u v h₂ e₂
  have hs := sq s t h₃ e₃
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm) with h | h
  · exact Or.inl (inj _ _ _ _ h₁ h₂ h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hs.symm) with g | g
  · exact Or.inr (Or.inl (inj _ _ _ _ h₁ h₃ g))
  exact Or.inr (Or.inr (inj _ _ _ _ h₂ h₃ (neg_injective (h.symm.trans g))))
