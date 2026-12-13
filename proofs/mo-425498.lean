import OMAStatements.S_mo_425498
import Mathlib

/-!
The signs of the coefficients select a diagonal joining the two extreme corners.
Apply the intermediate value theorem along that diagonal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx hx' hy hy'
    have h : ContinuousOn (fun t : ℝ => a*t+b*t) (Set.Icc 0 1) := by fun_prop
    have k : ContinuousOn (fun t : ℝ => a*t+b*(1-t)) (Set.Icc 0 1) := by fun_prop
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one h
        (show a*x+b*y ∈ Set.Icc (a*0+b*0) (a*1+b*1) from ⟨by nlinarith, by nlinarith⟩)
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, he⟩
    · obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one k
        (show a*x+b*y ∈ Set.Icc (a*0+b*(1-0)) (a*1+b*(1-1)) from ⟨by nlinarith, by nlinarith⟩)
      exact ⟨t, 1-t, ht.1, ht.2, sub_nonneg.mpr ht.2, sub_le_self _ ht.1, Or.inr (by ring), he⟩
    · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one k
        (show a*x+b*y ∈ Set.Icc (a*1+b*(1-1)) (a*0+b*(1-0)) from ⟨by nlinarith, by nlinarith⟩)
      exact ⟨t, 1-t, ht.1, ht.2, sub_nonneg.mpr ht.2, sub_le_self _ ht.1, Or.inr (by ring), he⟩
    · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one h
        (show a*x+b*y ∈ Set.Icc (a*1+b*1) (a*0+b*0) from ⟨by nlinarith, by nlinarith⟩)
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, he⟩
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
