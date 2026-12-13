import OMAStatements.S_mo_364413
import Mathlib

/-!
Check each primorial and modular power by kernel reduction.
For minimality it suffices to rule out division of the proposed order
by each of its prime factors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  have cert (a b n m : ℕ) (hm : primorial a = m) (hn : 0 < n)
      (he : b ^ n % m = 1 % m)
      (hd : ∀ p : ℕ, p.Prime → p ∣ n → b ^ (n / p) % m ≠ 1 % m) :
      IsLeast {k : ℕ | 0 < k ∧ b ^ k ≡ 1 [MOD primorial a]} n := by
    rw [hm]
    have eq (k : ℕ) : (b : ZMod m) ^ k = 1 ↔ b ^ k % m = 1 % m := by
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
    have ho : orderOf (b : ZMod m) = n :=
      orderOf_eq_of_pow_and_pow_div_prime hn ((eq n).mpr he)
        (fun p hp h hpow => hd p hp h ((eq _).mp hpow))
    refine ⟨⟨hn, he⟩, ?_⟩
    intro k hk
    have d := orderOf_dvd_of_pow_eq_one ((eq k).mpr hk.2)
    rw [ho] at d
    exact Nat.le_of_dvd hk.1 d
  have gap (a b : ℕ) (h : ∀ p : Fin b, a < p.val → ¬ p.val.Prime) :
      ∀ p : ℕ, a < p → p < b → ¬ p.Prime :=
    fun p ha hb => h ⟨p, hb⟩ ha
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, gap _ _ (by decide +kernel), ?_⟩
  · apply cert 2 3 1 2 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    exact (hp.not_dvd_one h).elim
  · apply cert 3 5 2 6 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h
    subst p
    decide +kernel
  · apply cert 5 7 4 30 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 4 = 2 ^ 2 by decide] at h
    have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
    subst p
    decide +kernel
  · apply cert 7 11 6 210 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 6 = 2 * 3 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with h | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
      subst p
      decide +kernel
  · apply cert 11 13 20 2310 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 20 = 2 ^ 2 * 5 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with h | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      subst p
      decide +kernel
  · apply cert 13 17 60 30030 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 60 = 2 ^ 2 * 3 * 5 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with (h | h) | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      subst p
      decide +kernel
  · apply cert 17 19 120 510510 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 120 = 2 ^ 3 * 3 * 5 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with (h | h) | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      subst p
      decide +kernel
  · apply cert 19 23 144 9699690 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 144 = 2 ^ 4 * 3 ^ 2 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with h | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
  · apply cert 23 29 7920 223092870 (by decide +kernel) (by decide) (by decide +kernel)
    intro p hp h
    rw [show 7920 = 2 ^ 4 * 3 ^ 2 * 5 * 11 by decide] at h
    simp only [hp.dvd_mul] at h
    rcases h with ((h | h) | h) | h
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h)
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      subst p
      decide +kernel
    · have hval := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h
      subst p
      decide +kernel
