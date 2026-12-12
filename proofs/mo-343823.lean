import OMAStatements.S_mo_343823
import Mathlib

/-!
`(1 - X)^d = 1 - d X + X^2 Q`, so `hypClass d = X (d + X T)`; products of such classes are
`X^r (∏ d_i + X (…))`. Euler characteristics only see coefficients `≤ n`; the coefficients of
`(1 - X)^m` are `(-1)^k C(m,k)` and partial alternating sums are given by
`Int.alternating_sum_range_choose_eq_choose`. The remaining parts are elementary.
-/

open OMA.S_mo_343823 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  have L1 : ∀ {R : Type} [CommRing R] (d : ℕ), ∃ T : R[X],
      hypClass (R := R) d = X * ((d : R[X]) + X * T) := by
    intro R _ d
    have aux : ∀ e : ℕ, ∃ Q : R[X], (1 - X) ^ e = 1 - (e : R[X]) * X + X ^ 2 * Q := by
      intro e
      induction e with
      | zero => exact ⟨0, by simp⟩
      | succ e ih =>
        obtain ⟨Q, hQ⟩ := ih
        exact ⟨(1 - X) * Q + (e : R[X]), by rw [pow_succ, hQ]; push_cast; ring⟩
    obtain ⟨Q, hQ⟩ := aux d
    exact ⟨-Q, by unfold hypClass; rw [hQ]; ring⟩
  have B1 : ∀ {R : Type} [CommRing R] (r : ℕ) (d : Fin r → ℕ),
      k0Eq r (∏ i : Fin r, hypClass (R := R) (d i)) ((∏ i : Fin r, (d i : R)) • X ^ r) := by
    intro R _ r d
    choose T hT using fun i => L1 (R := R) (d i)
    unfold k0Eq
    have e1 : ∏ i : Fin r, hypClass (R := R) (d i) = X ^ r * ∏ i, ((d i : R[X]) + X * T i) := by
      rw [Finset.prod_congr rfl (fun i _ => hT i), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have e2 : (∏ i : Fin r, (d i : R)) • (X : R[X]) ^ r = X ^ r * ∏ i, (d i : R[X]) := by
      rw [smul_eq_C_mul, map_prod, mul_comm _ (X ^ r)]
      simp only [map_natCast]
    rw [e1, e2, ← mul_sub, pow_succ]
    refine mul_dvd_mul_left _ ?_
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_prod, eval_prod]
    simp
  have hc : ∀ m k : ℕ, ((1 - X : ℤ[X]) ^ m).coeff k = (-1) ^ k * (m.choose k : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp [coeff_one]
    | succ m ih =>
      intro k
      rw [pow_succ, mul_sub, mul_one, coeff_sub]
      cases k with
      | zero => simp [ih]
      | succ k =>
        rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ']
        push_cast
        ring
  have hone : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (1 : ℤ[X]).coeff k = 1 := by
    intro n
    rw [Finset.sum_range_succ']
    simp [coeff_one]
  have h3a : ∀ (n : ℕ) (p q : ℤ[X]), k0Eq n p q → eulerChar n p = eulerChar n q := by
    intro n p q h
    unfold eulerChar
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := (X_pow_dvd_iff.mp h) k (Finset.mem_range.mp hk)
    rw [coeff_sub, sub_eq_zero] at this
    exact this
  have hev : ∀ (n : ℕ) (c : ℤ), eulerChar n (c • (X : ℤ[X]) ^ n) = c := by
    intro n c
    unfold eulerChar
    simp
  have h3b : ∀ (n : ℕ) (d : Fin n → ℕ),
      eulerChar n (∏ i : Fin n, hypClass (R := ℤ) (d i)) = ∏ i : Fin n, (d i : ℤ) := by
    intro n d
    rw [h3a n _ _ (B1 n d), hev]
  refine ⟨⟨?_, B1⟩, ?_, ⟨h3a, h3b, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro R _ d
    obtain ⟨T, hT⟩ := L1 (R := R) d
    unfold codimFiltration
    rw [hT, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact ⟨T, by ring⟩
  · intro R _ n p q hpq y z rY rZ degY degZ hy hrY hz hrZ
    subst hy hz hpq
    unfold codimFiltration at hrY hrZ
    obtain ⟨a, rfl⟩ := hrY
    obtain ⟨b, rfl⟩ := hrZ
    unfold k0Eq
    refine ⟨C degY * b + C degZ * a + X * a * b, ?_⟩
    rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, C_mul]
    ring
  · intro n m hm1 hmn
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold eulerChar
    simp only [hc]
    rw [Int.alternating_sum_range_choose_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · intro n
    unfold eulerChar
    simp only [hc]
    rw [Int.alternating_sum_range_choose_eq_choose, Nat.choose_self]
    simp
  · intro n d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    unfold eulerChar hypClass
    simp only [coeff_sub, hc, Finset.sum_sub_distrib]
    rw [Int.alternating_sum_range_choose_eq_choose, hone, Nat.add_sub_cancel]
  · intro n d hd h
    have h1 := h3a n _ _ h
    rw [h3b] at h1
    have e0 : eulerChar n (0 : ℤ[X]) = 0 := by
      unfold eulerChar
      simp
    rw [e0] at h1
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by have := hd i; omega) h1
  · intro m hm
    refine ⟨mul_right_injective₀ (by omega), ZMod.intCast_surjective, fun x => ?_⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  · intro m hm
    have : Fact (1 < m) := ⟨by omega⟩
    exact zero_ne_one
  · intro G _ φ hadd hm r ms hpos
    have hzero : ∀ m : ℕ, 0 < m → φ (0, [m]) = 0 := by
      intro m h
      have h1 := hm m h
      exact add_left_cancel (h1.symm.trans (add_zero _).symm)
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have h := hadd 0 r [m] ms
      rw [zero_add] at h
      calc φ (r, m :: ms) = φ (0, [m]) + φ (r, ms) := h
        _ = φ (r, []) := by
          rw [hzero m (hpos m (by simp)), zero_add, ih (fun k hk => hpos k (by simp [hk]))]
