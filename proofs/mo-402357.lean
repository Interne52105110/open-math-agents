import OMAStatements.S_mo_402357
import Mathlib

/-!
A prime power `p ^ k` has proper divisors `1, p, …, p ^ (k - 1)`, whose sum is less than `p ^ k`.

For the two congruences, let `m` be 4 or 3 and `r` be 3 or 2. In `ZMod m` a product `x * y = r`
forces `x + y = 0`, and `r` is not a square. So for `n ≡ r` the map `d ↦ n / d` is an involution
of the divisors of `n` without fixed point that pairs each divisor with one of opposite residue:
the sum of the divisors of `n` is `0` modulo `m`. For a perfect number this sum is `2 * n`, which
is `2` modulo 4 in the first case and `1` modulo 3 in the second.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402357.main := by
  have key : ∀ (m : ℕ) (r : ZMod m) (n : ℕ), 0 < n →
      (∀ x y : ZMod m, x * y = r → x + y = 0) → (∀ x : ZMod m, x * x ≠ r) →
      (n : ZMod m) = r → ((∑ d ∈ n.divisors, d : ℕ) : ZMod m) = 0 := by
    intro m r n hn h1 h2 hnr
    rw [Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      apply h1
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hnr]
    · intro d hd _ hfix
      have hdd : d * d = n :=
        calc d * d = d * (n / d) := by rw [hfix]
          _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      apply h2 (d : ZMod m)
      rw [← Nat.cast_mul, hdd, hnr]
    · intro d hd
      rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp hperf
    have hsum := hperf.1
    rw [Nat.properDivisors_prime_pow hp, Finset.sum_map] at hsum
    have hlt : ∑ i ∈ Finset.range k, p ^ i < p ^ k :=
      Nat.geomSum_lt hp.two_le fun i hi => Finset.mem_range.mp hi
    exact absurd hsum (Nat.ne_of_lt hlt)
  · intro n hperf hmod
    have hpos : 0 < n := hperf.2
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    have hn3 : (n : ZMod 4) = 3 := by
      have h := (ZMod.natCast_eq_natCast_iff n 3 4).mpr hmod
      exact_mod_cast h
    have h0 := key 4 3 n hpos (by decide) (by decide) hn3
    rw [hσ, Nat.cast_mul, hn3] at h0
    exact absurd h0 (by decide)
  · intro n hperf hmod
    have hpos : 0 < n := hperf.2
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    have hn2 : (n : ZMod 3) = 2 := by
      have h := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hmod
      exact_mod_cast h
    have h0 := key 3 2 n hpos (by decide) (by decide) hn2
    rw [hσ, Nat.cast_mul, hn2] at h0
    exact absurd h0 (by decide)
