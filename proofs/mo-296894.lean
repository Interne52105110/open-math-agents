import OMAStatements.S_mo_296894
import Mathlib

/-!
Gauss reduction by hand. Take a nonzero vector (p, r) of minimal value (it exists since Q is
positive definite). Minimality forces gcd(p, r) = 1, so it extends to a basis; translating the
second vector by a multiple of the first makes the middle coefficient lie in [-A', A').
Minimality also gives A' ≤ C'. The value A' is not 1 (Q does not represent 1) and not 2
(then the reduced form would be (2, -2, even), so Q would only take even values, against
primitivity). The bound 3 C' ≤ l + 1 then follows from 4 A' C' - B'^2 = 4 l.
-/

open OMA.S_mo_296894 in
theorem OMA.solution : type_of% @OMA.S_mo_296894.main := by
  intro l hl4 hl0 Q hpd hprim hrep hdisc
  have hA : 0 < Q.A := by
    unfold BinQuadForm.IsPosDef at hpd
    exact hpd.1
  have hd : Q.B * Q.B - 4 * Q.A * Q.C = -4 * l := by
    unfold BinQuadForm.disc at hdisc
    exact hdisc
  unfold BinQuadForm.IsPrimitive at hprim
  have hpos : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < Q.eval x y := by
    intro x y hxy
    have key : 4 * Q.A * Q.eval x y = (2 * Q.A * x + Q.B * y) ^ 2 + 4 * l * y ^ 2 := by
      unfold BinQuadForm.eval
      linear_combination (-y ^ 2) * hd
    have h2 : 0 < (2 * Q.A * x + Q.B * y) ^ 2 + 4 * l * y ^ 2 := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hxy with h | h
          · exact h
          · exact absurd hy h
        have h3 : 2 * Q.A * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hx
        have h4 := lt_of_le_of_ne (sq_nonneg (2 * Q.A * x)) (Ne.symm (pow_ne_zero 2 h3))
        rw [hy]
        have e : (2 * Q.A * x + Q.B * 0) ^ 2 + 4 * l * 0 ^ 2 = (2 * Q.A * x) ^ 2 := by ring
        rw [e]
        exact h4
      · have : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
        nlinarith [sq_nonneg (2 * Q.A * x + Q.B * y)]
    nlinarith
  classical
  have hex : ∃ n : ℕ, ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ Q.eval x y = n :=
    ⟨(Q.eval 1 0).toNat, 1, 0, Or.inl one_ne_zero,
      (Int.toNat_of_nonneg (hpos 1 0 (Or.inl one_ne_zero)).le).symm⟩
  obtain ⟨p, r, hpr, hmin⟩ := Nat.find_spec hex
  have hle : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → Q.eval p r ≤ Q.eval x y := by
    intro x y hxy
    have h1 := Nat.find_min' hex ⟨x, y, hxy, (Int.toNat_of_nonneg (hpos x y hxy).le).symm⟩
    have h2 := Int.toNat_of_nonneg (hpos x y hxy).le
    omega
  have hcop : IsCoprime p r := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg1 : ((Int.gcd p r : ℕ) : ℤ) ∣ p := Int.gcd_dvd_left ..
    have hg2 : ((Int.gcd p r : ℕ) : ℤ) ∣ r := Int.gcd_dvd_right ..
    obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd p r := ⟨_, rfl⟩
    rw [← hg] at hg1 hg2 ⊢
    obtain ⟨p', hp'⟩ := hg1
    obtain ⟨r', hr'⟩ := hg2
    have hnz : p' ≠ 0 ∨ r' ≠ 0 := by
      by_cases h1 : p' = 0
      · right
        intro h2
        rw [h1, mul_zero] at hp'
        rw [h2, mul_zero] at hr'
        rcases hpr with h | h
        · exact h hp'
        · exact h hr'
      · exact Or.inl h1
    have h3 := hle p' r' hnz
    have h4 := hpos p' r' hnz
    have h5 : Q.eval p r = (g : ℤ) ^ 2 * Q.eval p' r' := by
      rw [hp', hr']
      unfold BinQuadForm.eval
      ring
    have h6 : (g : ℤ) ^ 2 ≤ 1 := by nlinarith
    have h7 : (g : ℤ) ≤ 1 := by nlinarith
    rcases Nat.lt_or_ge g 1 with h | h
    · have hg0 : g = 0 := by omega
      rw [hg0] at h5
      have := hpos p r hpr
      norm_num at h5
      omega
    · omega
  obtain ⟨u, v, huv⟩ := hcop
  have ha0 : 0 < Q.eval p r := hpos p r hpr
  have h2a : (0 : ℤ) < 2 * Q.eval p r := by linarith
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ,
      B0 = 2 * Q.A * p * (-v) + Q.B * (p * u + (-v) * r) + 2 * Q.C * r * u := ⟨_, rfl⟩
  obtain ⟨K, M, hdm, hM0, hM1⟩ : ∃ K M : ℤ, 2 * Q.eval p r * K + M = B0 + Q.eval p r ∧
      0 ≤ M ∧ M < 2 * Q.eval p r :=
    ⟨_, _, Int.mul_ediv_add_emod (B0 + Q.eval p r) (2 * Q.eval p r),
      Int.emod_nonneg _ h2a.ne', Int.emod_lt_of_pos _ h2a⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = -v - K * p := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = u - K * r := ⟨_, rfl⟩
  have hdet : p * s - q * r = 1 := by
    rw [hq, hs]
    linear_combination huv
  obtain ⟨Bn, hBn'⟩ : ∃ Bn : ℤ,
      Bn = 2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s := ⟨_, rfl⟩
  have hBnM : Bn = M - Q.eval p r := by
    rw [hBn', hq, hs]
    rw [hB0] at hdm
    unfold BinQuadForm.eval at hdm ⊢
    linear_combination -hdm
  have hqs : q ≠ 0 ∨ s ≠ 0 := by
    by_cases hq0 : q = 0
    · right
      intro hs0
      rw [hq0, hs0] at hdet
      simp at hdet
    · exact Or.inl hq0
  have hCge : Q.eval p r ≤ Q.eval q s := hle q s hqs
  have hdisc2 : Bn ^ 2 - 4 * Q.eval p r * Q.eval q s = -4 * l := by
    have e : Bn ^ 2 - 4 * Q.eval p r * Q.eval q s
        = (p * s - q * r) ^ 2 * (Q.B * Q.B - 4 * Q.A * Q.C) := by
      rw [hBn']
      unfold BinQuadForm.eval
      ring
    rw [e, hdet, hd]
    ring
  have hrepr : ∀ x y : ℤ, Q.eval x y = Q.eval p r * (x * s - y * q) ^ 2
      + Bn * (x * s - y * q) * (y * p - x * r) + Q.eval q s * (y * p - x * r) ^ 2 := by
    intro x y
    rw [hBn']
    unfold BinQuadForm.eval
    linear_combination (-(Q.A * x * x + Q.B * x * y + Q.C * y * y) * (p * s - q * r + 1)) * hdet
  have hev : Even (Bn ^ 2) :=
    ⟨2 * (Q.eval p r * Q.eval q s - l), by linear_combination hdisc2⟩
  obtain ⟨t, ht⟩ := (Int.even_pow' two_ne_zero).mp hev
  have hE1 : Q.eval p r ≠ 1 := by
    intro h
    apply hrep
    unfold BinQuadForm.Represents
    exact ⟨p, r, h⟩
  have hE2 : Q.eval p r ≠ 2 := by
    intro h2
    have ht' : t = -1 ∨ t = 0 := by omega
    rcases ht' with h | h
    · have hC : 2 * Q.eval q s = l + 1 := by
        rw [ht, h, h2] at hdisc2
        linarith
      obtain ⟨c, hc⟩ : 2 ∣ Q.eval q s := by omega
      have hall : ∀ x y : ℤ, 2 ∣ Q.eval x y := by
        intro x y
        refine ⟨(x * s - y * q) ^ 2 - (x * s - y * q) * (y * p - x * r)
          + c * (y * p - x * r) ^ 2, ?_⟩
        rw [hrepr x y, h2, hc, ht, h]
        ring
      have hA2 : 2 ∣ Q.A := by
        have h0 := hall 1 0
        rwa [show Q.eval 1 0 = Q.A by unfold BinQuadForm.eval; ring] at h0
      have hC2 : 2 ∣ Q.C := by
        have h0 := hall 0 1
        rwa [show Q.eval 0 1 = Q.C by unfold BinQuadForm.eval; ring] at h0
      have h11 : 2 ∣ Q.A + Q.B + Q.C := by
        have h0 := hall 1 1
        rwa [show Q.eval 1 1 = Q.A + Q.B + Q.C by unfold BinQuadForm.eval; ring] at h0
      have hB2 : 2 ∣ Q.B := by omega
      rcases hprim 2 hA2 hB2 hC2 with h' | h' <;> omega
    · have hC : 2 * Q.eval q s = l := by
        rw [ht, h, h2] at hdisc2
        linarith
      omega
  have hE3 : 3 ≤ Q.eval p r := by omega
  refine ⟨p, q, r, s, hdet, hE3, hCge, ?_⟩
  rcases (by omega : Q.eval p r = 3 ∨ 4 ≤ Q.eval p r) with h3 | h4
  · have htt : t * t ≤ 1 := by
      rcases (by omega : t = -1 ∨ t = 0 ∨ t = 1) with h | h | h <;> subst h <;> norm_num
    rw [ht, h3] at hdisc2
    nlinarith
  · have hb1 : 0 ≤ Q.eval p r + Bn := by linarith
    have hb2 : 0 ≤ Q.eval p r - Bn := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hCge), mul_nonneg hb1 hb2,
      mul_nonneg (sub_nonneg.mpr h4) ha0.le]
