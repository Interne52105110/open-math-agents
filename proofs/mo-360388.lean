import OMAStatements.S_mo_360388
import Mathlib

/-!
Key fact: for an odd prime `p`, `p` divides the denominator of `B_{p-1}`. This follows from
von Staudt-Clausen: `B_{p-1} + sum of 1/q` (over primes `q` with `q - 1 ∣ p - 1`) is an integer;
multiplying by `p * D` with `D` the product of the other primes shows `p ∣ den`. Then `p` cannot
divide the (coprime) numerator, and every other coefficient is a multiple of the denominator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360388.main := by
  intro p hp hp2
  have hden : p ∣ (bernoulli (p - 1)).den := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hpk : p - 1 = 2 * k := by omega
    rw [hpk]
    obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
    set T := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hT
    have hpT : p ∈ T := by
      rw [hT, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp, by rw [hpk]⟩
    obtain ⟨D, hDd⟩ : ∃ D : ℕ, D = ∏ q ∈ T.erase p, q := ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ : ∃ M : ℕ, M = ∑ q ∈ T.erase p, ∏ q' ∈ (T.erase p).erase q, q' :=
      ⟨_, rfl⟩
    have hD : ¬ p ∣ D := by
      intro h
      rw [hDd] at h
      obtain ⟨q, hq, hpq⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff _).mp h
      have hq' := Finset.mem_erase.mp hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq'.2).2.1
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
    have hM : (D : ℚ) * ∑ q ∈ T.erase p, (1 : ℚ) / q = (M : ℚ) := by
      rw [hDd, hMd, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hq0 : (q : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.1.ne_zero
      rw [← Finset.mul_prod_erase (T.erase p) (fun x => (x : ℚ)) hq]
      rw [mul_comm, ← mul_assoc, one_div_mul_cancel hq0, one_mul]
    have hsplit : (1 : ℚ) / p + ∑ q ∈ T.erase p, (1 : ℚ) / q = ∑ q ∈ T, (1 : ℚ) / q :=
      Finset.add_sum_erase T (fun q : ℕ => (1 : ℚ) / q) hpT
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have e4 : (p : ℚ) * (1 / p) = 1 := mul_one_div_cancel hp0
    have key : (p : ℚ) * D * bernoulli (2 * k) = p * D * N - D - p * M := by
      linear_combination (-(p : ℚ) * D) * hN + ((p : ℚ) * D) * hsplit - (p : ℚ) * hM
        - (D : ℚ) * e4
    have hmd := Rat.mul_den_eq_num (bernoulli (2 * k))
    have key2 : (p : ℚ) * D * (bernoulli (2 * k)).num
        = (p * D * N - D - p * M) * (bernoulli (2 * k)).den := by
      linear_combination ((bernoulli (2 * k)).den : ℚ) * key - ((p : ℚ) * D) * hmd
    have hZ : (p : ℤ) * D * (bernoulli (2 * k)).num
        = ((p : ℤ) * D * N - D - p * M) * (bernoulli (2 * k)).den := by
      exact_mod_cast key2
    have hdiv : (p : ℤ) ∣ ((p : ℤ) * D * N - D - p * M) * (bernoulli (2 * k)).den :=
      ⟨D * (bernoulli (2 * k)).num, by rw [← hZ]; ring⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hdiv with h | h
    · have h2 : (p : ℤ) ∣ ((p : ℤ) * D * N - p * M) - (p * D * N - D - p * M) :=
        dvd_sub ⟨D * N - M, by ring⟩ h
      have h3 : ((p : ℤ) * D * N - p * M) - (p * D * N - D - p * M) = D := by ring
      rw [h3] at h2
      exact absurd (Int.natCast_dvd_natCast.mp h2) hD
    · exact Int.natCast_dvd_natCast.mp h
  refine ⟨?_, ?_⟩
  · intro h
    rw [OMA.S_mo_360388.coeff, if_pos rfl] at h
    have h1 : p ∣ (bernoulli (p - 1)).num.natAbs := Int.natCast_dvd.mp h
    have h4 := Nat.dvd_gcd h1 hden
    rw [(bernoulli (p - 1)).reduced.gcd_eq_one] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  · intro n hn
    rw [OMA.S_mo_360388.coeff, if_neg (by omega)]
    exact dvd_neg.mpr (Dvd.dvd.mul_right
      (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hden) _) _)
