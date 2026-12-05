import OMAStatements.S_mo_235975
import Mathlib

/-!
When `a ≠ 0`, `b / a ≠ 0` is equivalent to `b ≠ 0` and `b / a = 1` to `b = a`;
the second part is `mul_div_cancel₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨⟨fun ⟨ha, hb, hab⟩ => ⟨ha, div_ne_zero hb ha, fun h => hab ((div_eq_one_iff_eq ha).1 h).symm⟩,
    fun ⟨ha, hb, hab⟩ => ⟨ha, fun h => hb (by rw [h, zero_div]),
      fun h => hab (by rw [← h, div_self ha])⟩⟩, fun ha => mul_div_cancel₀ b ha⟩
