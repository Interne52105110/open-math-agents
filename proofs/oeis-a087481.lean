import OMAStatements.S_oeis_a087481
import Mathlib

/-!
Modulo 2 every Littlewood polynomial reduces to 1 + X + ... + X^n; when n+1 is a prime p with
2 of order p-1 this is the irreducible cyclotomic polynomial over ZMod 2, hence every sign choice
is irreducible (monic + irreducible reduction). If n+1 is composite, a cyclotomic factor of a
smaller prime divides the all-positive polynomial. The involution p(X) -> (-1)^n p(-X) flips the
sign of the X^(n-1) coefficient and preserves irreducibility, so the count is even.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a087481.main := by
  obtain ⟨cf, hcf⟩ : ∃ cf : Bool → ℤ, cf true = 1 ∧ cf false = -1 := ⟨fun b => if b then 1 else -1, rfl, rfl⟩
  have hL : ∀ n (s : Fin n → Bool), OMA.S_oeis_a087481.littlewood n s
      = X ^ n + ∑ i : Fin n, C (cf (s i)) * X ^ (i : ℕ) := by
    intro n s
    unfold OMA.S_oeis_a087481.littlewood
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases s i <;> simp [hcf.1, hcf.2]
  have hmon : ∀ n (s : Fin n → Bool), (OMA.S_oeis_a087481.littlewood n s).Monic := by
    intro n s
    rw [hL]
    exact (monic_X_pow n).add_of_left (by rw [degree_X_pow]; exact degree_sum_fin_lt _)
  have hdeg : ∀ n (s : Fin n → Bool), (OMA.S_oeis_a087481.littlewood n s).natDegree = n := by
    intro n s
    rw [hL, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
      natDegree_X_pow]
  have h2 : ∀ b, Int.castRingHom (ZMod 2) (cf b) = 1 := by
    intro b
    cases b
    · rw [hcf.2, map_neg, map_one]
      decide
    · rw [hcf.1, map_one]
  have hmap : ∀ n (s : Fin n → Bool),
      (OMA.S_oeis_a087481.littlewood n s).map (Int.castRingHom (ZMod 2))
        = ∑ i ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ i := by
    intro n s
    rw [hL]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, h2, map_one, one_mul, Finset.sum_range_succ,
      Finset.sum_range, add_comm]
  have Hmod : ∀ n (s : Fin n → Bool),
      Irreducible (∑ i ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ i) →
        Irreducible (OMA.S_oeis_a087481.littlewood n s) := by
    intro n s h
    exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (hmon n s)
      (by rw [hmap n s]; exact h)
  have hcount : ∀ n, Irreducible (∑ i ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ i) →
      OMA.S_oeis_a087481.count n = 2 ^ n := by
    intro n h
    unfold OMA.S_oeis_a087481.count
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun s => Hmod n s h))]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    classical
    obtain ⟨σ, hσ⟩ : ∃ σ : (Fin n → Bool) → (Fin n → Bool),
        ∀ s i, σ s i = if Even (n + (i : ℕ)) then s i else !s i := ⟨_, fun _ _ => rfl⟩
    have hinv : Function.Involutive σ := by
      intro s
      funext i
      by_cases h : Even (n + (i : ℕ)) <;> simp [hσ, h]
    have hid : ∀ s, OMA.S_oeis_a087481.littlewood n (σ s)
        = (-1) ^ n * (OMA.S_oeis_a087481.littlewood n s).comp (-X) := by
      intro s
      rw [hL, hL]
      simp only [Polynomial.comp, eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [neg_pow (X : ℤ[X]), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [neg_pow (X : ℤ[X])]
        rcases Nat.even_or_odd (n + (i : ℕ)) with h | h
        · have h1 : ((-1 : ℤ[X])) ^ n * (-1) ^ (i : ℕ) = 1 := by rw [← pow_add, h.neg_one_pow]
          have hc : C (cf (σ s i)) = C (cf (s i)) := by rw [hσ, if_pos h]
          linear_combination (X ^ (i : ℕ)) * hc - C (cf (s i)) * X ^ (i : ℕ) * h1
        · have h1 : ((-1 : ℤ[X])) ^ n * (-1) ^ (i : ℕ) = -1 := by rw [← pow_add, h.neg_one_pow]
          have hc : C (cf (σ s i)) = - C (cf (s i)) := by
            rw [hσ, if_neg (Nat.not_even_iff_odd.mpr h)]
            cases s i <;> simp [hcf.1, hcf.2]
          linear_combination (X ^ (i : ℕ)) * hc - C (cf (s i)) * X ^ (i : ℕ) * h1
    have hirr : ∀ s, Irreducible (OMA.S_oeis_a087481.littlewood n s) →
        Irreducible (OMA.S_oeis_a087481.littlewood n (σ s)) := by
      intro s h
      rw [hid s, irreducible_isUnit_mul (isUnit_neg_one.pow n)]
      exact (MulEquiv.irreducible_iff Polynomial.algEquivAevalNegX).mpr h
    let ρ : Equiv.Perm {s : Fin n → Bool // Irreducible (OMA.S_oeis_a087481.littlewood n s)} :=
      Equiv.subtypeEquiv (Function.Involutive.toPerm σ hinv)
        (fun s => ⟨hirr s, fun h => by have := hirr (σ s) h; rwa [hinv s] at this⟩)
    have hρ : ρ ^ 2 ^ 1 = 1 := by
      rw [pow_one, sq]
      exact Equiv.ext fun x => Subtype.ext (hinv x.1)
    unfold OMA.S_oeis_a087481.count
    rw [Nat.card_eq_fintype_card]
    by_contra hnd
    obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hnd hρ
    have h2' : σ x.1 = x.1 := congrArg Subtype.val hx
    have h3 := congrFun h2' ⟨n - 1, by omega⟩
    have hodd : ¬ Even (n + ((⟨n - 1, by omega⟩ : Fin n) : ℕ)) :=
      Nat.not_even_iff_odd.mpr ⟨n - 1, by show n + (n - 1) = 2 * (n - 1) + 1; omega⟩
    rw [hσ, if_neg hodd] at h3
    cases hb : x.1 ⟨n - 1, by omega⟩ <;> simp [hb] at h3
  · intro n hn hc
    by_contra hp
    have hall : ∀ s, Irreducible (OMA.S_oeis_a087481.littlewood n s) := by
      intro s
      by_contra hs
      have := Finite.card_subtype_lt (p := fun s => Irreducible (OMA.S_oeis_a087481.littlewood n s)) hs
      have hc2 : Nat.card (Fin n → Bool) = 2 ^ n := by simp
      unfold OMA.S_oeis_a087481.count at hc
      omega
    have hs0 := hall (fun _ => true)
    have hgeo : OMA.S_oeis_a087481.littlewood n (fun _ => true)
        = ∑ i ∈ Finset.range (n + 1), (X : ℤ[X]) ^ i := by
      rw [hL]
      simp only [Finset.sum_range_succ, Finset.sum_range, hcf.1, map_one, one_mul, add_comm]
    have hq := Nat.minFac_prime (show n + 1 ≠ 1 by omega)
    have hdvd := Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (Nat.minFac_dvd (n + 1)) hq.ne_one
    rw [← hgeo] at hdvd
    rcases hs0.dvd_iff.mp hdvd with hu | hass
    · refine not_isUnit_of_natDegree_pos _ ?_ hu
      rw [natDegree_cyclotomic, Nat.totient_prime hq]
      have := hq.two_le
      omega
    · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hass)
      rw [hdeg, natDegree_cyclotomic, Nat.totient_prime hq] at this
      have h2le := hq.two_le
      have heq : (n + 1).minFac = n + 1 := by omega
      exact hp (heq ▸ hq)
  · intro p hp hp2 hord
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hord ⊢
    apply hcount
    have := Fact.mk hp
    rw [← Polynomial.cyclotomic_prime]
    refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := n + 1) ?_ dvd_rfl ?_
    · intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    · rw [natDegree_cyclotomic, Nat.totient_prime hp, ← orderOf_units, ZMod.coe_unitOfCoprime,
        Nat.cast_ofNat, hord, Nat.add_sub_cancel]
  · apply hcount
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm, ← C_1]
    exact Polynomial.irreducible_of_degree_eq_one (degree_X_add_C 1)
