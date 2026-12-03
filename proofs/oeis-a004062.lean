import OMAStatements.S_oeis_a004062
import Mathlib

/-!
Five divides `6 ^ k - 1`, say `6 ^ k - 1 = 5 * m`, and then the repunit is `m`. If `m` is prime,
take the primes `5` and `m`. Conversely, if `5 * m = p * q` with `p` and `q` prime, then the prime
`5` divides `p` or `q`, so it equals one of them, and `m` equals the other one.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a004062.main := by
  intro k _
  have h5 : 5 ∣ 6 ^ k - 1 := by
    have h1 : 6 ^ k % 5 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have h := Nat.dvd_sub_mod (n := 5) (6 ^ k)
    rwa [h1] at h
  obtain ⟨m, hm⟩ := h5
  have hr : OMA.S_oeis_a004062.repunit6 k = m := by
    unfold OMA.S_oeis_a004062.repunit6
    rw [hm]
    exact Nat.mul_div_cancel_left m (by norm_num)
  rw [hr, hm]
  constructor
  · intro hp
    exact ⟨5, m, by norm_num, hp, rfl⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    have h5p : (5 : ℕ) ∣ p * q := Dvd.intro m hpq
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5p with h | h
    · have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
      subst hp5
      have hmq : m = q := Nat.eq_of_mul_eq_mul_left (by norm_num) hpq
      rw [hmq]
      exact hq
    · have hq5 : 5 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
      subst hq5
      have hmp : m = p := Nat.eq_of_mul_eq_mul_left (by norm_num) (hpq.trans (mul_comm p 5))
      rw [hmp]
      exact hp
