import OMAStatements.S_mo_477204
import Mathlib

/-!
We take sigma = 5 and show denominator n is at most n ^ 4. The weighted sum is T / n for an
integer T, a double sum of n * n values of totientInverse at divisors k of n, each bounded in
absolute value by k * k, hence by n ^ 2; so the absolute value of T is at most n ^ 4. The quotient
etaCoeff n / (T / n) is (etaCoeff n * n) /. T, whose denominator divides T.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477204.main := by
  refine ⟨5, fun s hs => LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => ?_⟩⟩
  show ‖((OMA.S_mo_477204.denominator n : ℕ) : ℂ)‖ ≤ 1 * (n : ℝ) ^ ((5 : ℝ) - 1)
  rw [Complex.norm_natCast, one_mul, show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  suffices h : OMA.S_mo_477204.denominator n ≤ n ^ 4 by exact_mod_cast h
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ) (B : ℤ), (∀ i ∈ s, |f i| ≤ B) →
      |∑ i ∈ s, f i| ≤ (s.card : ℤ) * B := fun s f B h =>
    (Finset.abs_sum_le_sum_abs f s).trans
      ((Finset.sum_le_card_nsmul s (fun i => |f i|) B h).trans_eq (nsmul_eq_mul _ _))
  have hti : ∀ k : ℕ, k ≤ n → |OMA.S_mo_477204.totientInverse k| ≤ (n : ℤ) ^ 2 := by
    intro k hk
    calc |∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)|
        ≤ ∑ d ∈ k.divisors, |ArithmeticFunction.moebius d * (d : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ k.divisors, (n : ℤ) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, Nat.abs_cast]
          have h1 := ArithmeticFunction.abs_moebius_le_one (n := d)
          have h2 : (d : ℤ) ≤ n := by exact_mod_cast (Nat.divisor_le hd).trans hk
          exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
      _ = (k.divisors.card : ℤ) * n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℤ) ^ 2 := by
          have h4 : (k.divisors.card : ℤ) ≤ n := by
            exact_mod_cast (Nat.card_divisors_le_self k).trans hk
          rw [sq]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hg : ∀ c : ℤ, Int.gcd c (n : ℤ) ≤ n := fun c => Nat.gcd_le_right _ (by omega)
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hT : |∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
      OMA.S_mo_477204.totientInverse (Int.gcd (OMA.S_mo_477204.curvePolynomial x y) (n : ℤ))|
      ≤ (n : ℤ) ^ 4 := by
    refine (hsum _ _ ((n : ℤ) * n ^ 2) fun y _ => ?_).trans_eq ?_
    · exact (hsum _ _ _ fun x _ => hti _ (hg _)).trans_eq (by rw [hcard])
    · rw [hcard]
      ring
  have hw : OMA.S_mo_477204.weightedSum n = ((∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
      OMA.S_mo_477204.totientInverse (Int.gcd (OMA.S_mo_477204.curvePolynomial x y) (n : ℤ)) :
      ℤ) : ℚ) / n := by
    simp only [OMA.S_mo_477204.weightedSum, Int.cast_sum]
  obtain ⟨T, hT, hw⟩ : ∃ T : ℤ, |T| ≤ (n : ℤ) ^ 4 ∧
      OMA.S_mo_477204.weightedSum n = (T : ℚ) / n := ⟨_, hT, hw⟩
  unfold OMA.S_mo_477204.denominator
  rw [hw]
  split_ifs with h0
  · exact Nat.one_le_pow _ _ (by omega)
  · have hT0 : T ≠ 0 := by
      rintro rfl
      simp at h0
    have heq : (OMA.S_mo_477204.etaCoeff n : ℚ) / ((T : ℚ) / n) =
        Rat.divInt (OMA.S_mo_477204.etaCoeff n * n) T := by
      rw [Rat.divInt_eq_div, Int.cast_mul, Int.cast_natCast, div_div_eq_mul_div]
    rw [heq]
    have hle : ((Rat.divInt (OMA.S_mo_477204.etaCoeff n * n) T).den : ℤ) ≤ |T| :=
      Int.le_of_dvd (abs_pos.mpr hT0) ((dvd_abs _ _).mpr (Rat.den_dvd _ _))
    have h5 : ((Rat.divInt (OMA.S_mo_477204.etaCoeff n * n) T).den : ℤ) ≤ (n : ℤ) ^ 4 :=
      hle.trans hT
    exact_mod_cast h5
