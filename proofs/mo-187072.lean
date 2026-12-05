import OMAStatements.S_mo_187072
import Mathlib

/-!
The statement is false. Take q = 4 and a = 1, a = 3: the roots of unity are i and -i, so the
difference of the two twisted sums is a sum of i^N - (-i)^N over the disk. Since a sum of two
squares is never 3 mod 4, each term has nonnegative imaginary part, equal to 2 when N is 1 mod 4.
The points (2i+1, 2j) with i, j < s lie in the disk of radius squared 8 s^2, so the imaginary
part is at least 2 s^2, while the two estimates with the same c 4 and delta = 1/16 bound the
norm of the difference by s^2.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187072.main) := by
  rintro ⟨c, hc⟩
  have hI : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = Complex.I := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hI3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = -Complex.I := by
    have e : (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
        = ((3 : ℕ) : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I, pow_succ, Complex.I_sq]
    ring
  have key : ∀ n : ℕ, n % 4 ≠ 3 → 0 ≤ (Complex.I ^ n - (-Complex.I) ^ n).im ∧
      (n % 4 = 1 → (Complex.I ^ n - (-Complex.I) ^ n).im = 2) := by
    intro n hn
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
      ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
    have h4 : (-Complex.I) ^ 4 = 1 := by
      rw [neg_pow, Complex.I_pow_four]
      norm_num
    rw [pow_add, pow_add, pow_mul, pow_mul, Complex.I_pow_four, h4, one_pow,
      one_mul, one_mul]
    interval_cases r
    · exact ⟨by norm_num, fun h => by omega⟩
    · exact ⟨by norm_num, fun _ => by norm_num⟩
    · exact ⟨by norm_num, fun h => by omega⟩
    · exact (hn (by omega)).elim
  have nsq : ∀ u v : ℤ, ((u ^ 2 + v ^ 2).toNat) % 4 ≠ 3 := by
    intro u v h
    have hz : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
    have gen : ∀ t : ℤ, 0 ≤ t → t.toNat % 4 = 3 → ((4 : ℕ) : ℤ) ∣ t - 3 := by
      intro t ht h'
      omega
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + v ^ 2 - 3) 4).mpr
      (gen _ (by positivity) h)
    push_cast at h0
    exact hz u v (sub_eq_zero.mp h0)
  obtain ⟨N1, hN1⟩ := hc 1 4 one_pos (by norm_num) (by norm_num) (1 / 16) (by norm_num)
  obtain ⟨N3, hN3⟩ := hc 3 4 (by norm_num) (by norm_num) (by norm_num) (1 / 16) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = N1 + N3 + 1 := ⟨_, rfl⟩
  have hx1 : 8 * s ^ 2 ≥ N1 := by nlinarith
  have hx3 : 8 * s ^ 2 ≥ N3 := by nlinarith
  have b1 := hN1 (8 * s ^ 2) hx1
  have b3 := hN3 (8 * s ^ 2) hx3
  have tri := norm_sub_le
    (OMA.S_mo_187072.twist 1 4 (8 * s ^ 2) - c 4 * ((8 * s ^ 2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
    (OMA.S_mo_187072.twist 3 4 (8 * s ^ 2) - c 4 * ((8 * s ^ 2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
  rw [sub_sub_sub_cancel_right] at tri
  have cx : ((8 * s ^ 2 : ℕ) : ℝ) = 8 * (s : ℝ) ^ 2 := by push_cast; ring
  have s1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ s := by omega
    exact_mod_cast this
  let F : ℤ × ℤ → ℝ := fun p =>
    (Complex.I ^ (p.1 ^ 2 + p.2 ^ 2).toNat - (-Complex.I) ^ (p.1 ^ 2 + p.2 ^ 2).toNat).im
  let g : ℕ × ℕ → ℤ × ℤ := fun ij => (2 * (ij.1 : ℤ) + 1, 2 * (ij.2 : ℤ))
  have inj : ∀ x ∈ Finset.range s ×ˢ Finset.range s, ∀ y ∈ Finset.range s ×ˢ Finset.range s,
      g x = g y → x = y := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [g, Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    constructor <;> omega
  have sub : (Finset.range s ×ˢ Finset.range s).image g ⊆
      OMA.S_mo_187072.disk (8 * s ^ 2) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    have hi : (i : ℤ) + 1 ≤ s := by omega
    have hj : (j : ℤ) + 1 ≤ s := by omega
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    simp only [OMA.S_mo_187072.disk, Finset.product_eq_sprod, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, g]
    push_cast
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, by positivity,
      by nlinarith⟩
  have low : 2 * (s : ℝ) ^ 2 ≤
      (OMA.S_mo_187072.twist 1 4 (8 * s ^ 2) - OMA.S_mo_187072.twist 3 4 (8 * s ^ 2)).im := by
    simp only [OMA.S_mo_187072.twist]
    rw [← Finset.sum_sub_distrib, Complex.im_sum, hI, hI3]
    calc 2 * (s : ℝ) ^ 2 = ∑ _ij ∈ Finset.range s ×ˢ Finset.range s, (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ = ∑ p ∈ (Finset.range s ×ˢ Finset.range s).image g, F p := by
          rw [Finset.sum_image inj]
          apply Finset.sum_congr rfl
          rintro ⟨i, j⟩ _
          have e : (2 * (i : ℤ) + 1) ^ 2 + (2 * (j : ℤ)) ^ 2
              = 4 * ((i : ℤ) ^ 2 + i + (j : ℤ) ^ 2) + 1 := by ring
          have odd : ((2 * (i : ℤ) + 1) ^ 2 + (2 * (j : ℤ)) ^ 2).toNat % 4 = 1 := by
            rw [e]
            have : 0 ≤ (i : ℤ) ^ 2 + i + (j : ℤ) ^ 2 := by positivity
            generalize (i : ℤ) ^ 2 + i + (j : ℤ) ^ 2 = t at this ⊢
            omega
          exact ((key _ (nsq _ _)).2 odd).symm
      _ ≤ ∑ p ∈ OMA.S_mo_187072.disk (8 * s ^ 2), F p :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => (key _ (nsq _ _)).1)
  have hn := Complex.im_le_norm
    (OMA.S_mo_187072.twist 1 4 (8 * s ^ 2) - OMA.S_mo_187072.twist 3 4 (8 * s ^ 2))
  rw [cx] at b1 b3
  nlinarith
