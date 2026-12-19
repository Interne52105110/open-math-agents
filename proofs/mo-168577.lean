import OMAStatements.S_mo_168577
import Mathlib

/-!
The Hecke relation at 0 gives F(1/2) = -4 F(0), the conjugation symmetry makes F(0) real, and
the Γ₀(11) element (4,-1;-11,3) sends 1/3 to -1/2 and 0 to -1/3, which gives the real part of
F(-1/3). Both edge values then have real part -5F(0)/2 and opposite imaginary parts. The lattice
condition, read with integer coefficients, forces the integer equations n(k'-l') = 1 and
k(2m+n) = 1, and the positivity and orientation hypotheses fix the signs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hP hQ hf0 hper hconj hΓ hH hL harea
  unfold OMA.S_mo_168577.periodLattice at hL
  have hH0 := hH 0
  simp only [zero_div, zero_add, mul_zero] at hH0
  have hp := hper (-1/2)
  rw [show (-1/2 : ℚ) + 1 = 1/2 by norm_num] at hp
  have hc0 := hconj 0
  rw [neg_zero] at hc0
  have hc3 := hconj (1/3)
  rw [show -(1/3 : ℚ) = -1/3 by norm_num] at hc3
  have key : F (-1/2) - F (-1/3) = F (1/3) - F 0 := by
    have h := hΓ 4 (-1) (-11) 3 (by norm_num) ⟨-1, by norm_num⟩ (1/3) 0 (by norm_num)
      (by norm_num)
    convert h using 3 <;> norm_num
  have h13 : F (1/3) = star (F (-1/3)) := by rw [hc3, star_star]
  rw [h13] at key
  have hA : F (-1/2) + F 0 + F 0 + F 0 + F 0 = 0 := by linear_combination hH0 - hp
  have hfi : (F 0).im = 0 := by
    have h := congrArg Complex.im hc0
    have h' : (star (F 0)).im = -(F 0).im := rfl
    linarith
  have hAr := congrArg Complex.re hA
  have hAi := congrArg Complex.im hA
  simp only [Complex.add_re, Complex.zero_re] at hAr
  simp only [Complex.add_im, Complex.zero_im] at hAi
  have hkr := congrArg Complex.re key
  simp only [Complex.sub_re] at hkr
  have hsz : (star (F (-1/3))).re = (F (-1/3)).re := rfl
  have hsr : (OMA.S_mo_168577.second F).re = -5/2 * (F 0).re := by
    have h : (OMA.S_mo_168577.second F).re = (F (-1/3)).re - (F 0).re := Complex.sub_re _ _
    linarith
  have htr : (OMA.S_mo_168577.third F).re = -5/2 * (F 0).re := by
    have h : (OMA.S_mo_168577.third F).re = (F (-1/2)).re - (F (-1/3)).re := Complex.sub_re _ _
    linarith
  have hsi : (OMA.S_mo_168577.second F).im = (F (-1/3)).im := by
    have h : (OMA.S_mo_168577.second F).im = (F (-1/3)).im - (F 0).im := Complex.sub_im _ _
    linarith
  have hti : (OMA.S_mo_168577.third F).im = -(F (-1/3)).im := by
    have h : (OMA.S_mo_168577.third F).im = (F (-1/2)).im - (F (-1/3)).im := Complex.sub_im _ _
    linarith
  have hzi : (F (-1/3)).im < 0 := by
    rw [hsr, htr, hsi, hti] at harea
    nlinarith
  obtain ⟨k, l, hk1, hk2⟩ := (hL P 0).mpr ⟨1, 0, by norm_num, by norm_num⟩
  obtain ⟨k', l', -, h22⟩ := (hL (P/2) Q).mpr ⟨0, 1, by norm_num, by norm_num⟩
  obtain ⟨m, n, h31, h32⟩ := (hL (OMA.S_mo_168577.second F).re
    (OMA.S_mo_168577.second F).im).mp ⟨1, 0, by norm_num, by norm_num⟩
  rw [hsi, hti] at hk2 h22
  rw [hsr, htr] at hk1
  rw [hsr] at h31
  rw [hsi] at h32
  have hkl : ((k:ℝ) - l) * (F (-1/3)).im = 0 := by linear_combination -hk2
  have hkl' : (k:ℝ) = l := by
    have h := (mul_eq_zero.mp hkl).resolve_right hzi.ne
    linarith
  have hP5 : P = -5 * k * (F 0).re := by
    rw [← hkl'] at hk1
    linear_combination hk1
  have hn : (n:ℝ) * ((k':ℝ) - l') = 1 := by
    have h : (F (-1/3)).im * (1 - n * (k' - l')) = 0 := by linear_combination h32 + n * h22
    have h' := (mul_eq_zero.mp h).resolve_left hzi.ne
    linarith
  have hnz : n * (k' - l') = 1 := by exact_mod_cast hn
  have hk : (k:ℝ) * (2 * m + n) = 1 := by
    have h : (F 0).re * ((k:ℝ) * (2 * m + n) - 1) = 0 := by
      rw [hP5] at h31
      linear_combination (2/5) * h31
    have h' := (mul_eq_zero.mp h).resolve_left hf0.ne'
    linarith
  have hkz : k * (2 * m + n) = 1 := by exact_mod_cast hk
  have hn1 : n = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hnz with h | h
    · rw [h, Int.cast_one] at h32
      linarith
    · exact h
  have hk1' : k = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkz with h | h
    · rw [h, Int.cast_one] at hP5
      linarith
    · exact h
  have hkR : (k:ℝ) = -1 := by rw [hk1']; norm_num
  have hnR : (n:ℝ) = -1 := by rw [hn1]; norm_num
  have hfre : (F 0).re = P / 5 := by
    rw [hkR] at hP5
    linarith
  have hsim : (OMA.S_mo_168577.second F).im = -Q := by rw [hsi, h32, hnR]; ring
  have htim : (OMA.S_mo_168577.third F).im = Q := by rw [hti, h32, hnR]; ring
  have hsre : (OMA.S_mo_168577.second F).re = -P/2 := by rw [hsr, hfre]; ring
  have htre : (OMA.S_mo_168577.third F).re = -P/2 := by rw [htr, hfre]; ring
  refine ⟨hfre, hfi, hsre, hsim, htre, htim, ?_, ?_, ?_⟩
  · show (F 0).re / P + (F 0).im / Q = 1/5
    rw [hfre, hfi, div_add_div _ _ hP.ne' hQ.ne', div_eq_iff (mul_ne_zero hP.ne' hQ.ne')]
    ring
  · show (OMA.S_mo_168577.second F).re / P + (OMA.S_mo_168577.second F).im / Q = -3/2
    rw [hsre, hsim, div_add_div _ _ hP.ne' hQ.ne', div_eq_iff (mul_ne_zero hP.ne' hQ.ne')]
    ring
  · show (OMA.S_mo_168577.third F).re / P + (OMA.S_mo_168577.third F).im / Q = 1/2
    rw [htre, htim, div_add_div _ _ hP.ne' hQ.ne', div_eq_iff (mul_ne_zero hP.ne' hQ.ne')]
    ring
