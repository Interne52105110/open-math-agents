import OMAStatements.S_mo_431405
import Mathlib

/-!
Evaluate the two numerical identities. Positive exponents kill the zero terms,
and an odd power preserves negative one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a b _ hb
    rw [one_pow, zero_pow (show b ≠ 0 by omega), sub_zero]
  · intro a b ha _ hb
    rw [zero_pow (show a ≠ 0 by omega), hb.neg_one_pow, zero_sub, neg_neg]
