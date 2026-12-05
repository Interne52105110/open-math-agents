import OMAStatements.S_mo_455736
import Mathlib

/-!
Look at `p mod 3`. If `p ≡ 1`, then `3 ∣ 2p+1`, so the prime `2p+1` equals `3`, impossible for
`p ≥ 2`. If `p ≡ 2`, then `3 ∣ 2p-1`, so `2p-1 = 3` and `p = 2`. Otherwise `3 ∣ p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · right
    omega
  · have hd : 3 ∣ 2 * p + 1 := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hplus 3 hd) with h' | h' <;> omega
  · have hd : 3 ∣ 2 * p - 1 := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hminus 3 hd) with h' | h' <;> omega
