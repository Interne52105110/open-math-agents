import OMAStatements.S_mo_432722
import Mathlib

/-!
Check the involution pointwise and use the prime order criterion and multiplicativity of sign.
-/

open OMA.S_mo_432722 in
theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have hn : doubleTransposition ≠ 1 := by
    intro e
    have h := DFunLike.congr_fun e 0
    exact (by decide : (1 : Fin 4) ≠ 0) h
  have hm : doubleTransposition * doubleTransposition = 1 := by
    ext i
    fin_cases i <;> rfl
  have ho : orderOf doubleTransposition = 2 := orderOf_eq_prime (by rw [sq, hm]) hn
  refine ⟨hn, hm, ho, ?_, ?_⟩
  · rw [doubleTransposition, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, ho]
