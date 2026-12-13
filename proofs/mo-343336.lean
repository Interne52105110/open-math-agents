import OMAStatements.S_mo_343336
import Mathlib

/-!
Use minus the integer degree away from zero and infinity at zero.
The degree bound on a sum reverses under negation.
-/

open RatFunc in
theorem OMA.solution : type_of% @OMA.S_mo_343336.main := by
  intro k _
  classical
  let v (x : RatFunc k) : WithTop ℤ := if x = 0 then ⊤ else ↑(-x.intDegree)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x = 0 <;> simp [v, h]
  · intro x y
    by_cases hx : x = 0
    · simp [v, hx]
    by_cases hy : y = 0
    · simp [v, hy]
    simp only [v, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
      intDegree_mul hx hy, ← WithTop.coe_add, neg_add]
  · intro x y
    by_cases hy : y = 0
    · rw [hy, add_zero]
      exact min_le_left _ _
    by_cases hx : x = 0
    · rw [hx, zero_add]
      exact min_le_right _ _
    by_cases h : x + y = 0
    · simp [v, h]
    simp only [v, if_neg hx, if_neg hy, if_neg h, min_le_iff, WithTop.coe_le_coe]
    rcases le_max_iff.mp (intDegree_add_le hy h) with e | e
    · exact Or.inl (neg_le_neg e)
    · exact Or.inr (neg_le_neg e)
  · intro u w hu hw
    have hu' := RatFunc.algebraMap_ne_zero hu
    have hw' := RatFunc.algebraMap_ne_zero hw
    simp only [v, if_neg (div_ne_zero hu' hw'), intDegree_div hu' hw',
      intDegree_polynomial, neg_sub]
    rfl
