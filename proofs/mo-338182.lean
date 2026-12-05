import OMAStatements.S_mo_338182
import Mathlib

/-!
An odd perfect number n is neither 1 nor prime, so its greatest prime factor p satisfies 1 < p < n.
For a divisor b of n with 0 < b < n, the divisors below b together with b are proper divisors of n,
whose sum is n; this gives the two upper bounds. The lower bounds are subset inclusions.
The radical is a proper divisor: otherwise sigma(n) = prod (q + 1) over the odd primes q of n,
so 2 ^ omega(n) divides 2 n, forcing omega(n) at most 1, i.e. n = 1 or n prime.
-/

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n hodd hperf
  have hpos : 0 < n := hperf.2
  have hsum : ∑ i ∈ n.properDivisors, i = n := hperf.1
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hsum
  have hnp : ¬ n.Prime := by
    intro hp
    have h1 := (Nat.sum_properDivisors_eq_one_iff_prime).mpr hp
    omega
  have key : ∀ b, b ∣ n → b < n → OMA.S_mo_338182.sumBelow n b ≤ n - b := by
    intro b hb hbn
    have hsub : insert b (n.divisors.filter (· < b)) ⊆ n.properDivisors := by
      intro d hd
      rw [Finset.mem_insert] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | hd
      · exact ⟨hb, hbn⟩
      · rw [Finset.mem_filter, Nat.mem_divisors] at hd
        exact ⟨hd.1.1, by omega⟩
    have hnot : b ∉ n.divisors.filter (· < b) := by
      simp
    have h2 := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
    rw [Finset.sum_insert hnot, hsum] at h2
    unfold OMA.S_mo_338182.sumBelow
    omega
  have h1n : 1 < n := by omega
  obtain ⟨p, hpmem, hpeq⟩ :=
    Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.mpr h1n) id
  have hgp : OMA.S_mo_338182.greatestPrimeFactor n = p := hpeq
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hpn : p < n := by
    rcases (Nat.le_of_dvd hpos hpd).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hpp) hnp
  have hrd : OMA.S_mo_338182.squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  have hrne : OMA.S_mo_338182.squarefreeRadical n ≠ n := by
    intro hr
    unfold OMA.S_mo_338182.squarefreeRadical at hr
    have hs : ArithmeticFunction.sigma 1 n = 2 * n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    have hs2 : ∏ a ∈ n.primeFactors, ArithmeticFunction.sigma 1 a = 2 * n := by
      rw [← ArithmeticFunction.IsMultiplicative.map_prod_of_prime
        ArithmeticFunction.isMultiplicative_sigma n.primeFactors
        (fun q hq => Nat.prime_of_mem_primeFactors hq), hr]
      exact hs
    have hfac : ∀ a ∈ n.primeFactors, ArithmeticFunction.sigma 1 a = a + 1 := by
      intro a ha
      have hap := Nat.prime_of_mem_primeFactors ha
      rw [ArithmeticFunction.sigma_one_apply, hap.divisors, Finset.sum_pair hap.one_lt.ne]
      omega
    rw [Finset.prod_congr rfl hfac] at hs2
    have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hs2, ← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro a ha
      have := Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors ha))
      omega
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
    rcases Nat.lt_or_ge n.primeFactors.card 2 with hc | hc
    · obtain h0 | h1 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
      · rw [Finset.card_eq_zero] at h0
        rw [h0, Finset.prod_empty] at hr
        exact hn1 hr.symm
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hamem : a ∈ n.primeFactors := by
          rw [ha]
          exact Finset.mem_singleton_self a
        rw [ha, Finset.prod_singleton] at hr
        exact hnp (hr ▸ Nat.prime_of_mem_primeFactors hamem)
    · obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow 2 hc).trans hdvd
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hk
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgp]
    have hsub : insert 1 (n.primeFactors.filter (· < p)) ⊆ n.divisors.filter (· < p) := by
      intro d hd
      rw [Finset.mem_insert] at hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      rcases hd with rfl | hd
      · exact ⟨⟨one_dvd n, hpos.ne'⟩, hpp.one_lt⟩
      · rw [Finset.mem_filter] at hd
        exact ⟨⟨Nat.dvd_of_mem_primeFactors hd.1, hpos.ne'⟩, hd.2⟩
    have hnot : 1 ∉ n.primeFactors.filter (· < p) := by
      intro h
      exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    have h2 := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
    rw [Finset.sum_insert hnot] at h2
    exact h2
  · rw [hgp]
    exact key p hpd hpn
  · have hsub : (OMA.S_mo_338182.squarefreeRadical n).properDivisors ⊆
        n.divisors.filter (· < OMA.S_mo_338182.squarefreeRadical n) := by
      intro d hd
      rw [Nat.mem_properDivisors] at hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd.1.trans hrd, hpos.ne'⟩, hd.2⟩
    exact Finset.sum_le_sum_of_subset (f := fun i => i) hsub
  · exact key _ hrd (lt_of_le_of_ne (Nat.le_of_dvd hpos hrd) hrne)
