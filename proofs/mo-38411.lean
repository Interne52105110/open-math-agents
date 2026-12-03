import OMAStatements.S_mo_38411
import Mathlib

/-!
The divisors `d` of `n` with `lam k d = 1` are exactly the products of the `k`-element subsets of
`n.primeFactors`, and the product map is injective on sets of primes (`Nat.primeFactors_prod`).
So the sum counts the `k`-element subsets of `n.primeFactors`.
-/

open OMA.S_mo_38411 in
theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  intro k n hn
  have hprime : ∀ s ∈ n.primeFactors.powersetCard k, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_powersetCard.mp hs).1 hp)
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑(n.primeFactors.powersetCard k) := by
    intro s hs t ht h
    have h' : ∏ p ∈ s, p = ∏ p ∈ t, p := h
    rw [← Nat.primeFactors_prod (hprime s hs), ← Nat.primeFactors_prod (hprime t ht), h']
  have hlam : ∀ d ∈ n.divisors, lam k d =
      if d ∈ (n.primeFactors.powersetCard k).image (fun s : Finset ℕ => ∏ p ∈ s, p)
      then 1 else 0 := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    unfold lam
    by_cases h : ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d
    · rw [if_pos h, if_pos]
      obtain ⟨s, hs1, hs2, hs3⟩ := h
      refine Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨?_, hs1⟩, hs3⟩
      intro p hp
      have h1 : p ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem _ hp
      rw [hs3] at h1
      exact Nat.mem_primeFactors.mpr ⟨hs2 p hp, h1.trans hdn, hn.ne'⟩
    · rw [if_neg h, if_neg]
      intro hm
      obtain ⟨s, hs, hs3⟩ := Finset.mem_image.mp hm
      exact h ⟨s, (Finset.mem_powersetCard.mp hs).2, hprime s hs, hs3⟩
  have hsub : (n.primeFactors.powersetCard k).image (fun s : Finset ℕ => ∏ p ∈ s, p)
      ⊆ n.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    have h1 : ∏ q ∈ s, q ∣ ∏ q ∈ n.primeFactors, q :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powersetCard.mp hs).1
    exact Nat.mem_divisors.mpr ⟨h1.trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩
  rw [Finset.sum_congr rfl hlam, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injOn hinj,
    Finset.card_powersetCard]
