import OMAStatements.S_mo_217654
import Mathlib

/-!
With N = 4 * 2^n, k = log 3 (N - 1) is positive and 3^k <= N - 1 < N, while N <= 3^(k+1) gives
3^k > 2^n. A p < N whose binary digits at n and n+1 vanish satisfies p < 2^n < 3^k, so its
ternary digit at k is 0, never 1: the filtered set is empty.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n hn N k
  have h2n : 2 ≤ 2 ^ n := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    rw [pow_one] at h
    exact h
  have hN : N = 4 * 2 ^ n := by
    show 2 ^ (n + 2) = 4 * 2 ^ n
    ring
  have hk1 : 3 ^ k ≤ N - 1 := Nat.pow_log_le_self 3 (by omega)
  have hk2 : N - 1 < 3 ^ k * 3 := by
    have h := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (N - 1)
    have e : 3 ^ (Nat.log 3 (N - 1)).succ = 3 ^ k * 3 := pow_succ 3 k
    rw [e] at h
    exact h
  have hkpos : 0 < k := Nat.log_pos (by norm_num) (by omega)
  have h3k : 2 ^ n < 3 ^ k := by omega
  refine ⟨hkpos, by omega, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp h
  obtain ⟨_, h1, h2, h3⟩ := h
  rw [Finset.mem_range] at hp
  unfold OMA.S_mo_217654.digit at h1 h2 h3
  have h2pos : 0 < 2 ^ n := by omega
  have e1 : p / 2 ^ n % 2 = 0 := h1
  have e2 : p / 2 ^ n / 2 % 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact h2
  have e3 : p / 3 ^ k % 3 = 1 := h3
  have ha : p / 2 ^ n < 4 := (Nat.div_lt_iff_lt_mul h2pos).mpr (by omega)
  have ha0 : p / 2 ^ n = 0 := by
    generalize p / 2 ^ n = a at e1 e2 ha
    omega
  have hpl : p < 2 ^ n := by
    have e := Nat.div_add_mod p (2 ^ n)
    rw [ha0, mul_zero, zero_add] at e
    rw [← e]
    exact Nat.mod_lt p h2pos
  rw [Nat.div_eq_of_lt (by omega)] at e3
  omega
