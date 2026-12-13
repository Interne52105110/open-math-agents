import OMAStatements.S_mo_313094
import Mathlib

/-!
Cancel the negative Betti number. Choose the charge to cancel the remaining factor, then use its positivity for unboundedness.
-/

open OMA.S_mo_313094 in
theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  have e (b p n : ℕ) : eulerChar b p n + signature p n = 2 * (1 - (b : ℤ) + p) := by
    unfold eulerChar signature
    omega
  have d (N : ℕ) (Q : ℤ) (b p n : ℕ) : ahsVirtualDim N Q b p n =
      4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (b : ℤ) + p) := by
    unfold ahsVirtualDim
    rw [e, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  refine ⟨fun b p n => ⟨e b p n, ⟨_, e b p n⟩⟩, d, ?_, ?_, ?_⟩
  · intro N h
    have hn : (2 : ℤ) ≤ N := by omega
    refine ⟨(N : ℤ)^2 - 1, 4*N - 1, by nlinarith, ?_⟩
    rw [d, Nat.cast_sub (by omega : 1 ≤ 4*N)]
    push_cast
    ring
  · intro N Q b p n
    rw [d, sub_neg]
  · intro N Q M h
    have hn : (2 : ℤ) ≤ N := by omega
    have hp : 1 ≤ (N : ℤ)^2 - 1 := by nlinarith
    let p := (4 * (N : ℤ) * Q - M).toNat
    refine ⟨p, ?_⟩
    rw [d, Nat.cast_zero, sub_zero]
    have hq : 4 * (N : ℤ) * Q - M ≤ p := Int.self_le_toNat _
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1 + (p : ℤ) by omega)]
