import OMAStatements.S_oeis_a350036
import Mathlib

/-!
The only prime factor of the prime P = (81^k + 1)/82 is P itself. k is odd, and in ZMod P
we have 3^(4k) = -1. The order e of 3^8 divides k, and 3^(4e) = -1, so P divides 81^e + 1;
a size argument forces e = k. Then the order of 3 is 8k, which divides P - 1.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  intro k hk p hp hpd
  obtain ⟨h82, hPp⟩ := hk
  have hPeq : 82 * ((81 ^ k + 1) / 82) = 81 ^ k + 1 := Nat.mul_div_cancel' h82
  generalize (81 ^ k + 1) / 82 = P at hPeq hPp hpd
  have hpP : p = P := (Nat.prime_dvd_prime_iff_eq hp hPp).mp hpd
  rw [hpP]
  have hkodd : k % 2 = 1 := by
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · exfalso
      have h1 : 81 ^ k % 82 = 1 := by
        rw [hj, pow_mul, Nat.pow_mod]
        norm_num
      omega
    · omega
  have hk1 : 1 ≤ k := by omega
  have hfact : Fact P.Prime := ⟨hPp⟩
  have hdvdZ : ∀ n : ℕ, (P ∣ 81 ^ n + 1) ↔ ((3 : ZMod P) ^ (4 * n) = -1) := by
    intro n
    have h81 : ((3 : ZMod P) ^ 4) = 81 := by norm_num
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [pow_mul, h81, eq_neg_iff_add_eq_zero]
  have hu : (3 : ZMod P) ^ (4 * k) = -1 := (hdvdZ k).mp (Dvd.intro_left 82 hPeq)
  have hne : (-1 : ZMod P) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hP2 : P = 2 := (Nat.prime_dvd_prime_iff_eq hPp Nat.prime_two).mp h2
    have : 81 ∣ 81 ^ k := dvd_pow_self 81 (by omega)
    omega
  have hu0 : (3 : ZMod P) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hu
    exact one_ne_zero (neg_eq_zero.mp hu.symm)
  have hu8 : (3 : ZMod P) ^ (8 * k) = 1 := by
    rw [show 8 * k = 4 * k * 2 by ring, pow_mul, hu]
    norm_num
  obtain ⟨e, he⟩ : ∃ e, e = orderOf ((3 : ZMod P) ^ 8) := ⟨_, rfl⟩
  have hek : e ∣ k := by
    rw [he]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul]
    exact hu8
  have hwe : ((3 : ZMod P) ^ 8) ^ e = 1 := by
    rw [he]
    exact pow_orderOf_eq_one _
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos hek (by omega)
  have h4e : (3 : ZMod P) ^ (4 * e) = -1 := by
    have hsq : (3 : ZMod P) ^ (4 * e) * (3 : ZMod P) ^ (4 * e) = 1 := by
      rw [← pow_add, show 4 * e + 4 * e = 8 * e by ring, pow_mul, hwe]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      obtain ⟨m, hm⟩ := hek
      apply hne
      rw [← hu, hm, show 4 * (e * m) = 4 * e * m by ring, pow_mul, h, one_pow]
    · exact h
  have hPe : P ∣ 81 ^ e + 1 := (hdvdZ e).mpr h4e
  have hek' : e = k := by
    by_contra hne'
    obtain ⟨m, hm⟩ := hek
    have hmodd : m % 2 = 1 := by
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' m
      · exfalso
        have : k = 2 * (e * j) := by rw [hm, hj]; ring
        omega
      · omega
    have hm1 : m ≠ 1 := by
      rintro rfl
      apply hne'
      rw [hm, mul_one]
    have hm3 : 3 ≤ m := by omega
    have ht : 81 ^ 1 ≤ 81 ^ e := Nat.pow_le_pow_right (by norm_num) he0
    rw [pow_one] at ht
    have hk3 : 81 ^ (3 * e) ≤ 81 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hm]; nlinarith)
    rw [pow_mul'] at hk3
    have hPle : P ≤ 81 ^ e + 1 := Nat.le_of_dvd (by positivity) hPe
    generalize 81 ^ e = t at ht hk3 hPle
    have h2 : 81 * 81 ≤ t * t := Nat.mul_le_mul ht ht
    have h3 : 81 * 81 * t ≤ t * t * t := Nat.mul_le_mul_right t h2
    nlinarith
  have hd8k : orderOf (3 : ZMod P) ∣ 8 * k := orderOf_dvd_of_pow_eq_one hu8
  have hkd : k ∣ orderOf (3 : ZMod P) := by
    rw [← hek', he]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hd4k : ¬ orderOf (3 : ZMod P) ∣ 4 * k := by
    intro h
    apply hne
    rw [← hu]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  have hd : orderOf (3 : ZMod P) = 8 * k := by
    obtain ⟨j, hj⟩ := hkd
    rw [hj] at hd8k hd4k ⊢
    have hj8 : j ∣ 8 := by
      rw [mul_comm 8 k] at hd8k
      exact (mul_dvd_mul_iff_left (by omega : k ≠ 0)).mp hd8k
    have hj4 : ¬ j ∣ 4 := fun h => hd4k (by rw [mul_comm 4 k]; exact Nat.mul_dvd_mul_left k h)
    have hj8' : j ≤ 8 := Nat.le_of_dvd (by norm_num) hj8
    interval_cases j <;> omega
  have hdP : orderOf (3 : ZMod P) ∣ P - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu0)
  rw [hd] at hdP
  obtain ⟨t, ht⟩ := hdP
  have hP2 := hPp.two_le
  have hPform : P = 1 + 8 * k * t := by omega
  rw [hPform, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)
