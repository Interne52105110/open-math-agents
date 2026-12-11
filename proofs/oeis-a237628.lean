import OMAStatements.S_oeis_a237628
import Mathlib

/-!
Existence: if every even number from 6 to 2n is a sum of two primes then (2n)! covers, and a
least covering product exists by well-ordering; the converse forgets the divisibility.
For a least product m: dividing m by a prime p keeps the covering property as soon as every
prime q ≤ 2n dividing m still divides m/p. This happens when p² divides m and when p > 2n, so
m is squarefree and its prime factors are at most 2n. Finally k ↦ {p, q} with p + q = 2k shows
that the n - 2 values of k are images of unordered pairs of prime factors, of which there are
r(r+1)/2.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a237628.main := by
  intro n _
  constructor
  · constructor
    · rintro ⟨m, -, hcov, -⟩ k hk3 hkn
      obtain ⟨p, q, hp, hq, -, -, hpq⟩ := hcov k hk3 hkn
      exact ⟨p, q, hp, hq, hpq⟩
    · intro hG
      have hne : {z : ℕ | 0 < z ∧ OMA.S_oeis_a237628.covers n z}.Nonempty := by
        refine ⟨(2 * n).factorial, Nat.factorial_pos _, fun k hk3 hkn => ?_⟩
        obtain ⟨p, q, hp, hq, hpq⟩ := hG k hk3 hkn
        exact ⟨p, q, hp, hq, Nat.dvd_factorial hp.pos (by omega),
          Nat.dvd_factorial hq.pos (by omega), hpq⟩
      obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min _ hne
      exact ⟨m, hm.1, hm.2, fun z hz hc => not_lt.mp (hmin z ⟨hz, hc⟩)⟩
  · intro m hm
    obtain ⟨hm0, hcov, hmin⟩ := hm
    have D : ∀ p q : ℕ, p.Prime → q.Prime → q ≠ p → p ∣ m → q ∣ m → q ∣ m / p := by
      intro p q hp hq hne hpm hqm
      rw [← Nat.mul_div_cancel' hpm] at hqm
      rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) hne
      · exact h
    have L : ∀ p : ℕ, p.Prime → p ∣ m →
        (∀ q : ℕ, q.Prime → q ≤ 2 * n → q ∣ m → q ∣ m / p) → False := by
      intro p hp hpm H
      have hz : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hpm) hp.pos
      have hc : OMA.S_oeis_a237628.covers n (m / p) := by
        intro k hk3 hkn
        obtain ⟨a, b, ha, hb, ham, hbm, hab⟩ := hcov k hk3 hkn
        exact ⟨a, b, ha, hb, H a ha (by omega) ham, H b hb (by omega) hbm, hab⟩
      have h1 := hmin (m / p) hz hc
      have h2 := Nat.div_lt_self hm0 hp.one_lt
      exact absurd h2 (not_lt.mpr h1)
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      refine L p hp (dvd_of_mul_left_dvd hpp) (fun q hq _ hqm => ?_)
      by_cases hqp : q = p
      · rw [hqp]
        exact Nat.dvd_div_of_mul_dvd hpp
      · exact D p q hp hq hqp (dvd_of_mul_left_dvd hpp) hqm
    · intro p hpm
      rw [Nat.mem_primeFactors] at hpm
      by_contra hgt
      exact L p hpm.1 hpm.2.1
        (fun q hq hq2 hqm => D p q hpm.1 hq (by omega) hpm.2.1 hqm)
    · intro r
      have hsub : Finset.Icc 3 n ⊆ (m.primeFactors.sym2).image
          (Sym2.lift ⟨fun a b : ℕ => (a + b) / 2,
            fun a b => congrArg (fun x => x / 2) (add_comm a b)⟩) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨a, b, ha, hb, ham, hbm, hab⟩ := hcov k hk.1 hk.2
        refine Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨ha, ham, hm0.ne'⟩,
            Nat.mem_primeFactors.mpr ⟨hb, hbm, hm0.ne'⟩⟩, ?_⟩
        show (a + b) / 2 = k
        omega
      have h1 : (Finset.Icc 3 n).card ≤ (m.primeFactors.sym2).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Nat.card_Icc, Finset.card_sym2, Nat.choose_two_right, Nat.add_sub_cancel,
        mul_comm] at h1
      have e : n - 2 = n + 1 - 3 := by omega
      rw [e]
      exact h1
