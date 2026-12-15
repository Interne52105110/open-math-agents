import OMAStatements.S_mo_390387
import Mathlib

/-!
Use explicit coordinates for the finite maps. Expand the two actions
using compatibility and read divisibility off the recursive orders.
-/

open OMA.S_mo_390387 in
theorem OMA.solution : type_of% @OMA.S_mo_390387.main := by
  have shift {n : ℕ} (i : Fin (n+1)) :
      (cycShift i).val = if i.val = n then 0 else i.val + 1 := by
    change (i.val + 1) % (n + 1) = _
    split
    · rename_i h
      rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have face {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
      (coface j i).val = if i.val < j.val then i.val else i.val + 1 := by
    unfold coface
    split <;> rfl
  have deg {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
      (codeg j i).val = if i.val ≤ j.val then i.val else i.val - 1 := by
    unfold codeg
    split <;> rfl
  have rev {n : ℕ} (i : Fin (n+1)) : (reflOp i).val = n - i.val := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b i
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply Fin.ext
      simp only [cycIter, cycShift, Nat.mod_add_mod, Nat.add_assoc]
    · apply Fin.ext
      simp only [cycIter, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm b a]
    · apply Fin.ext
      simp [cycIter, Nat.mod_eq_of_lt i.isLt]
    · intro j
      apply Fin.ext
      simp only [shift, face]
      split_ifs <;> omega
    · apply Fin.ext
      simp only [shift, face]
      split_ifs <;> omega
  · intro n i
    refine ⟨?_,?_,?_,?_⟩
    · apply Fin.ext
      rw [rev, rev]
      omega
    · apply Fin.ext
      simp only [rev, shift]
      split_ifs <;> omega
    · intro j
      apply Fin.ext
      simp only [rev, face]
      split_ifs <;> omega
    · intro j k
      apply Fin.ext
      simp only [rev, deg]
      split_ifs <;> omega
  · intro S G m e n f a b assoc unit assoc' unit' h₁ h₂ h₃ h₄ h₅ h₆
    constructor
    · intro x y z
      simp only [zsMul, assoc, assoc', h₁, h₂, h₃, h₄]
    · intro x
      simp [zsMul, (unit _).1, (unit _).2, (unit' _).1, (unit' _).2,
        (h₅ _).1, (h₅ _).2, (h₆ _).1, (h₆ _).2]
  · intro n
    have d : orderCyclic n ∣ orderSym n := by
      cases n with
      | zero => exact dvd_refl 1
      | succ n => exact dvd_mul_right (n + 2) (orderSym n)
    exact ⟨rfl,d,dvd_mul_left _ _,mul_dvd_mul (dvd_pow_self 2 (Nat.succ_ne_zero n)) d⟩
