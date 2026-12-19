import OMAStatements.S_mo_496439
import Mathlib

/-!
For the prime `(p)` of `ℤ`, the sum of `e(r) f(r)` over the primes `r` of `𝓞 K` above `p` equals
`[K : ℚ] = 4`, and `f(q) ≥ 1`, so `e(q) ≤ 4`. A prime `p` dividing `e(q) ≥ 2` then satisfies
`p ≤ 4`, hence `p = 2` or `p = 3`.
-/

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlies he hdvd
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have _ : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hq, hlies⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
        r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hmem⟩)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he4 : q.ramificationIdx ℤ ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  have hpe : p ≤ q.ramificationIdx ℤ := Nat.le_of_dvd (by omega) hdvd
  have hp2 := hp.two_le
  have h4 : p ≠ 4 := fun h => by
    rw [h] at hp
    exact absurd hp (by norm_num)
  omega
