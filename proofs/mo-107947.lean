import OMAStatements.S_mo_107947
import Mathlib

/-!
(1) For n ≥ 0 the exponent alpha 4 4 (n+3) = 1/(n+3) - 1/2 is negative, so each term is at
least 10C > 0 and the terms do not tend to zero.
(2) For positive integers with 1/d + 1/e + 1/f < 1 one has 1/d + 1/e + 1/f ≤ 41/42 (checked in
ℕ by cases), so alpha ≤ -1/42. The condition 2^max ≤ 10^k ≤ 2^(4k) gives d + e + f + k ≤ 13k,
hence 10^(k alpha) ≤ 10^(-(d+e+f+k)/546) = r^(d+e+f+k) with r = 10^(-1/546).
(3) The bound of (2) is a product of geometric series, which is summable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  have key : ∀ d e f : ℕ, 0 < d → 0 < e → 0 < f → d ≤ 3 → d * e + e * f + f * d < d * e * f →
      42 * (d * e + e * f + f * d) ≤ 41 * (d * e * f) := by
    intro d e f hd he hf hd3 h
    rcases le_or_gt e 6 with he6 | he6
    · interval_cases d <;> interval_cases e <;> omega
    · rcases le_or_gt f 6 with hf6 | hf6
      · interval_cases d <;> interval_cases f <;> omega
      · interval_cases d <;> nlinarith
  have keyall : ∀ d e f : ℕ, 0 < d → 0 < e → 0 < f → d * e + e * f + f * d < d * e * f →
      42 * (d * e + e * f + f * d) ≤ 41 * (d * e * f) := by
    intro d e f hd he hf h
    rcases le_or_gt d 3 with h3 | h3
    · exact key d e f hd he hf h3 h
    rcases le_or_gt e 3 with h3' | h3'
    · have := key e d f he hd hf h3' (by linarith)
      linarith
    rcases le_or_gt f 3 with h3'' | h3''
    · have := key f d e hf hd he h3'' (by linarith)
      linarith
    nlinarith [Nat.mul_le_mul (show 4 ≤ d by omega) (le_refl (e * f)),
      Nat.mul_le_mul (show 4 ≤ e by omega) (le_refl (d * f)),
      Nat.mul_le_mul (show 4 ≤ f by omega) (le_refl (d * e)), Nat.zero_le (d * e * f)]
  have hid : ∀ d e f : ℕ, 0 < d → 0 < e → 0 < f →
      OMA.S_mo_107947.alpha d e f * ((d : ℝ) * e * f) = ((d : ℝ) * e + e * f + f * d) - d * e * f := by
    intro d e f hd he hf
    have h1 : (d : ℝ)⁻¹ * d = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
    have h2 : (e : ℝ)⁻¹ * e = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr he.ne')
    have h3 : (f : ℝ)⁻¹ * f = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hf.ne')
    unfold OMA.S_mo_107947.alpha
    linear_combination ((e : ℝ) * f) * h1 + ((d : ℝ) * f) * h2 + ((d : ℝ) * e) * h3
  have hαb : ∀ d e f : ℕ, 0 < d → 0 < e → 0 < f → OMA.S_mo_107947.alpha d e f < 0 →
      OMA.S_mo_107947.alpha d e f ≤ -1 / 42 := by
    intro d e f hd he hf ha
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hf' : (0 : ℝ) < f := by exact_mod_cast hf
    have hP : (0 : ℝ) < d * e * f := mul_pos (mul_pos hd' he') hf'
    have hid' := hid d e f hd he hf
    have hlt : ((d * e + e * f + f * d : ℕ) : ℝ) < ((d * e * f : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hnat := keyall d e f hd he hf (by exact_mod_cast hlt)
    have hreal : (42 : ℝ) * ((d : ℝ) * e + e * f + f * d) ≤ 41 * ((d : ℝ) * e * f) := by
      exact_mod_cast hnat
    nlinarith
  have hr0 : (0 : ℝ) < (10 : ℝ) ^ (-(1 : ℝ) / 546) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (10 : ℝ) ^ (-(1 : ℝ) / 546) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hnn : ∀ d e f k : ℕ, 0 ≤ OMA.S_mo_107947.estimate C d e f k := by
    intro d e f k
    unfold OMA.S_mo_107947.estimate
    split_ifs
    · exact mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
    · exact le_refl 0
  have hbound : ∀ d e f k : ℕ, OMA.S_mo_107947.estimate C d e f k ≤
      C * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ (d + e + f + k) := by
    intro d e f k
    unfold OMA.S_mo_107947.estimate
    split_ifs with h
    · obtain ⟨hd, he, hf, ha, hk⟩ := h
      have hab := hαb d e f hd he hf ha
      have hM : max d (max e f) ≤ 4 * k := by
        have : 2 ^ max d (max e f) ≤ 2 ^ (4 * k) := by
          calc 2 ^ max d (max e f) ≤ 10 ^ k := hk
            _ ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
            _ = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
        exact (pow_le_pow_iff_right₀ (by norm_num)).mp this
      have hN : d + e + f + k ≤ 13 * k := by omega
      have hN' : ((d + e + f + k : ℕ) : ℝ) ≤ 13 * (k : ℝ) := by exact_mod_cast hN
      have hpow : ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ (d + e + f + k) =
          (10 : ℝ) ^ (-(1 : ℝ) / 546 * ((d + e + f + k : ℕ) : ℝ)) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [hpow]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    · exact mul_nonneg hC.le (pow_nonneg hr0.le _)
  refine ⟨?_, ⟨(10 : ℝ) ^ (-(1 : ℝ) / 546), hr0, hr1, hbound⟩, ?_⟩
  · intro hs
    have hge : ∀ n : ℕ, 10 * C ≤ 10 * C / (1 - (10 : ℝ) ^ OMA.S_mo_107947.alpha 4 4 (n + 3)) := by
      intro n
      have hneg : OMA.S_mo_107947.alpha 4 4 (n + 3) < 0 := by
        unfold OMA.S_mo_107947.alpha
        have h3 : (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 1 / 3 := by
          apply one_div_le_one_div_of_le (by norm_num)
          push_cast
          linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        simp only [Nat.cast_ofNat]
        linarith
      have hlt1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 10) hneg
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (OMA.S_mo_107947.alpha 4 4 (n + 3))
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have ht := hs.tendsto_atTop_zero
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 10 * C))).exists
    linarith [hge n]
  · set R := (10 : ℝ) ^ (-(1 : ℝ) / 546)
    have hg : Summable (fun k : ℕ => R ^ k) := summable_geometric_of_lt_one hr0.le hr1
    have hgn : 0 ≤ (fun k : ℕ => R ^ k) := fun k => pow_nonneg hr0.le k
    have h2 := hg.mul_of_nonneg hg hgn hgn
    have h3 := hg.mul_of_nonneg h2 hgn (fun q => mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg hr0.le _))
    have h4 := hg.mul_of_nonneg h3 hgn
      (fun q => mul_nonneg (pow_nonneg hr0.le _) (mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg hr0.le _)))
    refine Summable.of_nonneg_of_le (fun p => hnn _ _ _ _) (fun p => hbound _ _ _ _) ?_
    refine (h4.mul_left C).congr (fun p => ?_)
    simp only [pow_add]
    ring
