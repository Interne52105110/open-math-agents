import OMAStatements.S_mo_106989
import Mathlib

/-!
Apply abc with e = 1/84. Since 1/p + 1/q + 1/r < 1 forces 1/p + 1/q + 1/r ≤ 41/42, the radical of
x^p y^q z^r is at most x y z ≤ c^(41/42), so c ≤ K c^(3485/3528), i.e. c ≤ K^(3528/43).
All six numbers are then bounded by c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_106989.main := by
  have key : ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → q * r + p * r + p * q < p * q * r →
      42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
    intro p q r hp hq hr h
    have hp2 : 2 ≤ p := by
      by_contra hc
      obtain rfl : p = 1 := by omega
      nlinarith
    have hq2 : 2 ≤ q := by
      by_contra hc
      obtain rfl : q = 1 := by omega
      nlinarith
    have hr2 : 2 ≤ r := by
      by_contra hc
      obtain rfl : r = 1 := by omega
      nlinarith
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp2
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq2
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hr2
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb <;> rcases Nat.eq_zero_or_pos c with rfl | hc <;>
        nlinarith
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rcases Nat.eq_zero_or_pos c with rfl | hc <;> nlinarith
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · nlinarith
    nlinarith [Nat.le_mul_of_pos_right a hb, Nat.le_mul_of_pos_right b hc,
      Nat.le_mul_of_pos_right c ha]
  intro habc
  obtain ⟨K, hK, hbound⟩ := habc (1 / 84) (by norm_num)
  refine ⟨⌈K ^ ((3528 : ℝ) / 43)⌉₊, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hcop heq h
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  rw [one_div, one_div, one_div] at h
  have hmul : ((p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹) * (p * q * r) = q * r + p * r + p * q := by
    linear_combination ((q : ℝ) * r) * (inv_mul_cancel₀ hp') + ((p : ℝ) * r) * (inv_mul_cancel₀ hq')
      + ((p : ℝ) * q) * (inv_mul_cancel₀ hr')
  have hP : (0 : ℝ) < p * q * r := by positivity
  have hreal : ((q * r + p * r + p * q : ℕ) : ℝ) < ((p * q * r : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hk := key p q r hp hq hr (by exact_mod_cast hreal)
  have hk' : ((42 * (q * r + p * r + p * q) : ℕ) : ℝ) ≤ ((41 * (p * q * r) : ℕ) : ℝ) := by
    exact_mod_cast hk
  push_cast at hk'
  have hs : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹ ≤ 41 / 42 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hrad : ∀ n k : ℕ, 0 < n → 0 < k → OMA.S_mo_106989.rad (n ^ k) ≤ n := by
    intro n k hn hk
    unfold OMA.S_mo_106989.rad
    rw [Nat.primeFactors_pow n (by omega)]
    exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hab := hbound (x ^ p) (y ^ q) (z ^ r) (pow_pos (by omega) p) (pow_pos (by omega) q) hcop heq
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = OMA.S_mo_106989.rad (x ^ p) * OMA.S_mo_106989.rad (y ^ q) *
      OMA.S_mo_106989.rad (z ^ r) := ⟨_, rfl⟩
  rw [← hRdef] at hab
  have hR : R ≤ x * y * z := hRdef ▸ Nat.mul_le_mul (Nat.mul_le_mul (hrad x p (by omega) hp)
    (hrad y q (by omega) hq)) (hrad z r (by omega) hr)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ((z ^ r : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hCdef] at hab
  have hxp : x ^ p ≤ z ^ r := by rw [← heq]; exact Nat.le_add_right _ _
  have hyq : y ^ q ≤ z ^ r := by rw [← heq]; exact Nat.le_add_left _ _
  have hz1 : 1 ≤ z ^ r := Nat.one_le_pow r z (by omega)
  have hC1 : 1 ≤ C := by rw [hCdef]; exact_mod_cast hz1
  have hC0 : 0 < C := by linarith
  have hxC : (x : ℝ) ≤ C ^ ((p : ℝ)⁻¹) := by
    have h1 : (x : ℝ) ^ p ≤ C := by rw [hCdef]; exact_mod_cast hxp
    calc (x : ℝ) = ((x : ℝ) ^ p) ^ ((p : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hyC : (y : ℝ) ≤ C ^ ((q : ℝ)⁻¹) := by
    have h1 : (y : ℝ) ^ q ≤ C := by rw [hCdef]; exact_mod_cast hyq
    calc (y : ℝ) = ((y : ℝ) ^ q) ^ ((q : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hzC : (z : ℝ) ≤ C ^ ((r : ℝ)⁻¹) := by
    rw [hCdef, Nat.cast_pow, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have hxyz : (x : ℝ) * y * z ≤ C ^ ((41 : ℝ) / 42) := by
    calc (x : ℝ) * y * z ≤ C ^ ((p : ℝ)⁻¹) * C ^ ((q : ℝ)⁻¹) * C ^ ((r : ℝ)⁻¹) := by gcongr
      _ = C ^ ((p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹) := by rw [Real.rpow_add hC0, Real.rpow_add hC0]
      _ ≤ C ^ ((41 : ℝ) / 42) := Real.rpow_le_rpow_of_exponent_le hC1 hs
  have hRr : (R : ℝ) ≤ C ^ ((41 : ℝ) / 42) := by
    have : (R : ℝ) ≤ (x : ℝ) * y * z := by exact_mod_cast hR
    linarith
  have hpow : (R : ℝ) ^ (1 + 1 / 84 : ℝ) ≤ C ^ ((3485 : ℝ) / 3528) := by
    calc (R : ℝ) ^ (1 + 1 / 84 : ℝ) ≤ (C ^ ((41 : ℝ) / 42)) ^ (1 + 1 / 84 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hRr (by norm_num)
      _ = C ^ ((3485 : ℝ) / 3528) := by rw [← Real.rpow_mul hC0.le]; norm_num
  have hCK : C ≤ K * C ^ ((3485 : ℝ) / 3528) := hab.trans (mul_le_mul_of_nonneg_left hpow hK.le)
  have hsplit : C = C ^ ((3485 : ℝ) / 3528) * C ^ ((43 : ℝ) / 3528) := by
    rw [← Real.rpow_add hC0]; norm_num
  have hA : 0 < C ^ ((3485 : ℝ) / 3528) := by positivity
  have hB : C ^ ((43 : ℝ) / 3528) ≤ K := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left hc hA
    linarith
  have hCle : C ≤ K ^ ((3528 : ℝ) / 43) := by
    calc C = (C ^ ((43 : ℝ) / 3528)) ^ ((3528 : ℝ) / 43) := by
          rw [← Real.rpow_mul hC0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hcN : z ^ r ≤ ⌈K ^ ((3528 : ℝ) / 43)⌉₊ := by
    have := Nat.le_ceil (K ^ ((3528 : ℝ) / 43))
    have h2 : ((z ^ r : ℕ) : ℝ) ≤ (⌈K ^ ((3528 : ℝ) / 43)⌉₊ : ℝ) := hCdef ▸ hCle.trans this
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.le_self_pow (by omega) x).trans (hxp.trans hcN)
  · exact (Nat.le_self_pow (by omega) y).trans (hyq.trans hcN)
  · exact (Nat.le_self_pow (by omega) z).trans hcN
  · exact p.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hx p).trans (hxp.trans hcN))
  · exact q.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hy q).trans (hyq.trans hcN))
  · exact r.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hz r).trans hcN)
