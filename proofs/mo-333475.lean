import OMAStatements.S_mo_333475
import Mathlib

/-!
If b were nonzero, a + b √2 would be irrational, hence nonzero. So b = 0, and then a = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  have hb : b = 0 := by
    by_contra hb
    exact ((irrational_sqrt_two.ratCast_mul hb).ratCast_add a).ne_zero h
  subst hb
  refine ⟨?_, rfl⟩
  exact_mod_cast (by simpa using h : (a : ℝ) = 0)
