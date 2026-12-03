import OMAStatements.S_mo_408153
import Mathlib

/-!
Divisibility: for `p` odd or `r = 0`, Fermat gives `p ∣ a^(p-1) - 1` and `dvd_sub_pow_of_dvd_sub`
lifts this to `p^(r+1) ∣ a^((p-1)p^r) - 1`; for `p = 2`, `r > 0`, induction on `r` shows
`2^(r+2) ∣ a^(2^r) - 1` for odd `a`.
Sharpness: write `|d| = p^k u` with `p ∤ u`; testing `a = u` gives `u ∣ 1`. Lifting the exponent
gives a test value `a₀` (`1 + p` for `p` odd, `3` for `p = 2`) with `p^(e+1) ∤ a₀^m - 1`, so `k ≤ e`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro p r hp e he
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hfact : Fact p.Prime := ⟨hp⟩
  have hm0 : (p - 1) * p ^ r ≠ 0 :=
    Nat.mul_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt) (pow_ne_zero _ hp.ne_zero)
  have two_case : ∀ a : ℤ, ¬ (2 : ℤ) ∣ a → ∀ j : ℕ, (2 : ℤ) ^ (j + 3) ∣ a ^ (2 ^ (j + 1)) - 1 := by
    intro a ha j
    induction j with
    | zero =>
      have hodd : Odd a := Int.not_even_iff_odd.1 (fun h => ha (even_iff_two_dvd.1 h))
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨c, hc⟩ := Int.even_mul_succ_self k
      refine ⟨c, ?_⟩
      show a ^ 2 - 1 = 2 ^ 3 * c
      rw [hk]
      linear_combination (4 : ℤ) * hc
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * (2 ^ (j + 2) * c + 1), ?_⟩
      rw [pow_succ 2 (j + 1), pow_mul]
      linear_combination (a ^ 2 ^ (j + 1) + 1 + 2 ^ (j + 3) * c) * hc
  refine ⟨fun a ha => ?_, fun d hd => ?_⟩
  · by_cases h2 : p = 2 ∧ 0 < r
    · obtain ⟨rfl, hr⟩ := h2
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [he, if_pos ⟨rfl, hr⟩]
      have h3 := two_case a (by exact_mod_cast ha) j
      have e1 : (2 - 1) * 2 ^ (j + 1) = 2 ^ (j + 1) := by norm_num
      have e2 : j + 1 + 2 = j + 3 := by omega
      rw [e1, e2]
      exact_mod_cast h3
    · rw [he, if_neg h2]
      have hcop : IsCoprime a (p : ℤ) := ((Prime.coprime_iff_not_dvd hpZ).2 ha).symm
      have h1 := (Int.ModEq.pow_card_sub_one_eq_one hp hcop).symm.dvd
      have h3 := dvd_sub_pow_of_dvd_sub h1 r
      rw [one_pow, ← pow_mul] at h3
      exact h3
  · have key : ∃ a₀ : ℤ, ¬ (p : ℤ) ∣ a₀ ∧ ¬ (p : ℤ) ^ (e + 1) ∣ a₀ ^ ((p - 1) * p ^ r) - 1 := by
      by_cases h2 : p = 2 ∧ 0 < r
      · obtain ⟨rfl, hr⟩ := h2
        refine ⟨3, by norm_num, ?_⟩
        rw [he, if_pos ⟨rfl, hr⟩]
        have hv := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
          (by norm_num) (n := 2 ^ r) (pow_ne_zero _ two_ne_zero) (Nat.even_pow.2 ⟨even_two, hr.ne'⟩)
        rw [one_pow, padicValNat.prime_pow] at hv
        have h4 : padicValNat 2 (3 + 1) = 2 := by
          rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
        have h5 : padicValNat 2 (3 - 1) = 1 := by
          rw [show (3 - 1 : ℕ) = 2 by norm_num]
          exact padicValNat_self
        rw [h4, h5] at hv
        have hv' : padicValNat 2 (3 ^ (2 ^ r) - 1) = r + 2 := by omega
        have hne : 3 ^ (2 ^ r) - 1 ≠ 0 :=
          Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (pow_ne_zero _ two_ne_zero) (by norm_num))
        have hnd := pow_succ_padicValNat_not_dvd (p := 2) hne
        rw [hv'] at hnd
        intro h
        apply hnd
        have e1 : (2 - 1) * 2 ^ r = 2 ^ r := by norm_num
        rw [e1] at h
        have hle : 1 ≤ 3 ^ (2 ^ r) := Nat.one_le_pow _ _ (by norm_num)
        have h6 : ((2 ^ (r + 2 + 1) : ℕ) : ℤ) ∣ ((3 ^ (2 ^ r) - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]
          push_cast
          exact_mod_cast h
        exact Int.natCast_dvd_natCast.1 h6
      · by_cases hp2 : p = 2
        · subst hp2
          have hr : r = 0 := by
            by_contra h
            exact h2 ⟨rfl, Nat.pos_of_ne_zero h⟩
          subst hr
          refine ⟨3, by norm_num, ?_⟩
          rw [he, if_neg h2]
          norm_num
        · have hodd : Odd p := hp.odd_of_ne_two hp2
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            omega
          have hA : ¬ (p : ℤ) ∣ 1 + p := by
            intro h
            exact hpZ.not_dvd_one ((dvd_add_left (dvd_refl (p : ℤ))).1 h)
          refine ⟨1 + p, hA, ?_⟩
          rw [he, if_neg h2]
          have hnd1 : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hv := padicValNat.pow_sub_pow (p := p) (x := 1 + p) (y := 1) hodd (by omega)
            ⟨1, by omega⟩ (fun h => hA (by exact_mod_cast Int.natCast_dvd_natCast.2 h)) hm0
          rw [one_pow, show 1 + p - 1 = p by omega, padicValNat_self,
            padicValNat.mul (Nat.sub_ne_zero_of_lt hp.one_lt) (pow_ne_zero _ hp.ne_zero),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd1] at hv
          have hv' : padicValNat p ((1 + p) ^ ((p - 1) * p ^ r) - 1) = r + 1 := by omega
          have hne : (1 + p) ^ ((p - 1) * p ^ r) - 1 ≠ 0 :=
            Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hm0 (by omega))
          have hnd := pow_succ_padicValNat_not_dvd (p := p) hne
          rw [hv'] at hnd
          intro h
          apply hnd
          have hle : 1 ≤ (1 + p) ^ ((p - 1) * p ^ r) := Nat.one_le_pow _ _ (by omega)
          have h6 : ((p ^ (r + 1 + 1) : ℕ) : ℤ) ∣ (((1 + p) ^ ((p - 1) * p ^ r) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]
            push_cast
            exact_mod_cast h
          exact Int.natCast_dvd_natCast.1 h6
    obtain ⟨a₀, ha₀, hN⟩ := key
    have hd0 : d ≠ 0 := by
      rintro rfl
      apply hN
      rw [zero_dvd_iff.1 (hd a₀ ha₀)]
      exact dvd_zero _
    obtain ⟨k, u, hu, hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hd0) p hp.ne_one
    have hu1 : u = 1 := by
      have hud' : (u : ℤ) ∣ (d.natAbs : ℤ) := by
        rw [hdu]
        push_cast
        exact dvd_mul_left _ _
      have hud : (u : ℤ) ∣ d := Int.dvd_natAbs.1 hud'
      have h1 : (u : ℤ) ∣ (u : ℤ) ^ ((p - 1) * p ^ r) - 1 :=
        hud.trans (hd u (fun h => hu (Int.natCast_dvd_natCast.1 h)))
      have h2 : (u : ℤ) ∣ (u : ℤ) ^ ((p - 1) * p ^ r) := dvd_pow_self _ hm0
      have h3 : (u : ℤ) ∣ 1 := by
        have h4 := dvd_sub h2 h1
        rwa [sub_sub_cancel] at h4
      have h5 := Int.eq_one_of_dvd_one (by positivity) h3
      exact_mod_cast h5
    rw [hu1, mul_one] at hdu
    have hkle : k ≤ e := by
      by_contra hk
      apply hN
      have hpk : (p : ℤ) ^ k ∣ d := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, hdu]
      exact (pow_dvd_pow (p : ℤ) (by omega)).trans (hpk.trans (hd a₀ ha₀))
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, hdu]
    exact Nat.pow_dvd_pow p hkle
