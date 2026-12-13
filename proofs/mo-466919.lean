import OMAStatements.S_mo_466919
import Mathlib

/-!
In a factorization of pq, p divides one of the two factors.
After cancellation the remaining factors divide q. Use coprimality for the totient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  intro p q hp hq hne
  have hd : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    rw [Nat.mem_divisors, and_iff_left (mul_ne_zero hp.ne_zero hq.ne_zero)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩
      rcases hp.dvd_mul.mp (show p ∣ d * k by rw [← hk]; exact dvd_mul_right _ _) with h | h
      · obtain ⟨a, rfl⟩ := h
        rw [mul_assoc] at hk
        have ha := mul_left_cancel₀ hp.ne_zero hk
        rcases (Nat.dvd_prime hq).mp (show a ∣ q from ⟨k, ha⟩) with rfl | rfl
        · exact Or.inr (Or.inl (mul_one p))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · obtain ⟨a, rfl⟩ := h
        rw [mul_left_comm d p a] at hk
        exact ((Nat.dvd_prime hq).mp (show d ∣ q from ⟨a, mul_left_cancel₀ hp.ne_zero hk⟩)).imp
          id (fun e => Or.inr (Or.inl e))
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_dvd _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact dvd_refl _
  refine ⟨hd, ?_, ?_⟩
  · have h₁ : p < p * q := by nlinarith [hp.one_lt, hq.one_lt]
    have h₂ : q < p * q := by nlinarith [hp.one_lt, hq.one_lt]
    rw [hd, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      have hp1 := hp.one_lt
      have hq1 := hq.one_lt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
      Nat.totient_prime hq]
