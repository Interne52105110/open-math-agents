import OMAStatements.S_mo_324153
import Mathlib

/-!
Raising the real identity to the power `2d` turns it into an identity of integers:
`p^(f n d) P_i^(2d) = p^(2 f m + 2 f d i) Q_i^(2d)`. Taking `p`-adic valuations gives
`n/2 - i + v(P_i)/f = m/d + v(Q_i)/f` whenever `P_i ≠ 0`, so every element of the set is at
least `m/d`, with equality at an index where `p` does not divide `Q_i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hQ h
  obtain ⟨j, hj⟩ := hQ
  have hfact : Fact p.Prime := ⟨hp⟩
  set n := P.natDegree with hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ f := (pow_pos hp0 f).le
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e1 : (((p : ℝ) ^ f) ^ ((n : ℝ) / 2)) ^ (2 * d) = ((p : ℝ) ^ f) ^ (n * d) := by
    rw [← Real.rpow_mul_natCast hq, ← Real.rpow_natCast _ (n * d)]
    congr 1
    push_cast
    ring
  have e2 : (((p : ℝ) ^ f) ^ ((m : ℝ) / d)) ^ (2 * d) = ((p : ℝ) ^ f) ^ (2 * m) := by
    rw [← Real.rpow_mul_natCast hq, ← Real.rpow_natCast _ (2 * m)]
    congr 1
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff hdR]
    ring
  have key : ∀ i : ℕ, (p : ℤ) ^ (f * (n * d)) * P.coeff i ^ (2 * d) =
      (p : ℤ) ^ (f * (2 * m) + f * i * (2 * d)) * Q.coeff i ^ (2 * d) := by
    intro i
    have hi : ((p : ℝ) ^ f) ^ ((n : ℝ) / 2) * (P.coeff i : ℝ) =
        ((p : ℝ) ^ f) ^ ((m : ℝ) / d) * ((p : ℝ) ^ f) ^ i * (Q.coeff i : ℝ) := h i
    have h2 := congrArg (fun x : ℝ => x ^ (2 * d)) hi
    simp only [mul_pow, e1, e2] at h2
    have h3 : (((p : ℤ) ^ (f * (n * d)) * P.coeff i ^ (2 * d) : ℤ) : ℝ) =
        (((p : ℤ) ^ (f * (2 * m) + f * i * (2 * d)) * Q.coeff i ^ (2 * d) : ℤ) : ℝ) := by
      push_cast
      linear_combination h2
    exact_mod_cast h3
  have formula : ∀ i : ℕ, P.coeff i ≠ 0 →
      (n : ℚ) / 2 - i + (padicValInt p (P.coeff i) : ℚ) / f =
        (m : ℚ) / d + (padicValInt p (Q.coeff i) : ℚ) / f := by
    intro i hPi
    have hQi : Q.coeff i ≠ 0 := by
      intro h0
      have hne : (p : ℤ) ^ (f * (n * d)) * P.coeff i ^ (2 * d) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hpZ) (pow_ne_zero _ hPi)
      rw [key i, h0, zero_pow (by omega), mul_zero] at hne
      exact hne rfl
    have kq : (p : ℚ) ^ (f * (n * d)) * (P.coeff i : ℚ) ^ (2 * d) =
        (p : ℚ) ^ (f * (2 * m) + f * i * (2 * d)) * (Q.coeff i : ℚ) ^ (2 * d) := by
      exact_mod_cast key i
    have hv := congrArg (padicValRat p) kq
    rw [padicValRat.mul (pow_ne_zero _ hpQ) (pow_ne_zero _ (Int.cast_ne_zero.mpr hPi)),
      padicValRat.mul (pow_ne_zero _ hpQ) (pow_ne_zero _ (Int.cast_ne_zero.mpr hQi)),
      padicValRat.pow, padicValRat.pow, padicValRat.pow, padicValRat.pow,
      padicValRat.self hp.one_lt, padicValRat.of_int, padicValRat.of_int] at hv
    have hv' := congrArg (fun z : ℤ => (z : ℚ)) hv
    push_cast at hv'
    have hE : (f : ℚ) * n * d + 2 * d * (padicValInt p (P.coeff i) : ℚ) =
        2 * f * m + 2 * f * d * i + 2 * d * (padicValInt p (Q.coeff i) : ℚ) := by
      linear_combination hv'
    have hF : (f : ℚ) * (f : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hf'
    have hD : (d : ℚ) * (d : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hd'
    linear_combination ((f : ℚ)⁻¹ * (d : ℚ)⁻¹ / 2) * hE
      - ((n : ℚ) / 2 - i - m * (d : ℚ)⁻¹) * hF
      - (((n : ℚ) / 2 - i) * f * (f : ℚ)⁻¹
        + ((padicValInt p (P.coeff i) : ℚ) - (padicValInt p (Q.coeff i) : ℚ)) * (f : ℚ)⁻¹) * hD
  have hPj : P.coeff j ≠ 0 := by
    intro h0
    have k := key j
    rw [h0, zero_pow (by omega), mul_zero] at k
    rcases mul_eq_zero.mp k.symm with h1 | h1
    · exact pow_ne_zero _ hpZ h1
    · rw [pow_eq_zero_iff (by omega)] at h1
      exact hj (by rw [h1]; exact dvd_zero _)
  refine ⟨⟨j, hPj, ?_⟩, ?_⟩
  · rw [formula j hPj, padicValInt.eq_zero_of_not_dvd hj]
    simp
  · rintro y ⟨i, hPi, rfl⟩
    rw [formula i hPi]
    exact le_add_of_nonneg_right (by positivity)
