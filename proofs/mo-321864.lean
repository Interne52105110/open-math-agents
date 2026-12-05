import OMAStatements.S_mo_321864
import Mathlib

/-!
Everything is a finite computation over `ZMod 3`: injectivity of `trans` and the conjugation
identity are checked by `decide`. The cube of `action` is the identity and `action` is not, so
its order is the prime `3`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨by decide, by decide, ?_⟩
  exact orderOf_eq_prime (by decide) (by decide)
