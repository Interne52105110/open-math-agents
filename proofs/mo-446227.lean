import OMAStatements.S_mo_446227
import Mathlib

/-!
All parts are elementary algebra over an ordered field.
Part 1: the Frobenius norm of the trace-free part equals the norm minus `tr^2/3`;
for `B = 0` the integrand is a sum of squares, vanishing exactly when both blocks vanish.
Part 2: for each index, `(s + 2b)(s - 2b) ≥ 0` and `2(x^2+y^2) ≥ (x+y)^2` give `2 b^2 ≤ x^2 + y^2`.
Part 3: sign of products. Part 4: parity of powers of `-1`, and the witness `lp = lm = 0, b = 1`.
-/

open OMA.S_mo_446227 in
theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 htr
    have hW : ∀ A : Fin 3 → Fin 3 → F,
        frobSq3 (weylPart3 A) = frobSq3 A - trace3 A ^ 2 / 3 := by
      intro A
      simp [frobSq3, weylPart3, trace3]
      linear_combination ((A 0 0 + A 1 1 + A 2 2) ^ 2 / 3) * (mul_inv_cancel₀ h3)
    rw [hW, hW, ← htr]
    unfold gb4
    ring
  · intro F _ _ _ Ap Am h3 htr
    have hW : ∀ A : Fin 3 → Fin 3 → F,
        frobSq3 (weylPart3 A) = frobSq3 A - trace3 A ^ 2 / 3 := by
      intro A
      simp [frobSq3, weylPart3, trace3]
      linear_combination ((A 0 0 + A 1 1 + A 2 2) ^ 2 / 3) * (mul_inv_cancel₀ h3)
    have hnn : ∀ A : Fin 3 → Fin 3 → F, 0 ≤ frobSq3 A := by
      intro A
      unfold frobSq3
      positivity
    have hgb : gb4 Ap Am (fun _ _ => 0) = frobSq3 Ap + frobSq3 Am := by
      simp [gb4, frobSq3]
    have zeroOf : ∀ A : Fin 3 → Fin 3 → F, frobSq3 A = 0 → A = fun _ _ => 0 := by
      intro A h
      unfold frobSq3 at h
      have q00 := sq_nonneg (A 0 0)
      have q01 := sq_nonneg (A 0 1)
      have q02 := sq_nonneg (A 0 2)
      have q10 := sq_nonneg (A 1 0)
      have q11 := sq_nonneg (A 1 1)
      have q12 := sq_nonneg (A 1 2)
      have q20 := sq_nonneg (A 2 0)
      have q21 := sq_nonneg (A 2 1)
      have q22 := sq_nonneg (A 2 2)
      have a00 : A 0 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a01 : A 0 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a02 : A 0 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a10 : A 1 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a11 : A 1 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a12 : A 1 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a20 : A 2 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a21 : A 2 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      have a22 : A 2 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
      funext i j
      fin_cases i <;> fin_cases j <;> assumption
    refine ⟨?_, ?_⟩
    · rw [hgb]
      linarith [hnn Ap, hnn Am]
    constructor
    · intro h
      rw [hgb] at h
      have hp := zeroOf Ap (by linarith [hnn Ap, hnn Am])
      have hm := zeroOf Am (by linarith [hnn Ap, hnn Am])
      subst hp
      subst hm
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        simp [weylPart3, trace3]
      · intro i j
        simp [weylPart3, trace3]
      · simp [trace3]
    · rintro ⟨hWp, hWm, ht⟩
      have z1 : frobSq3 (weylPart3 Ap) = 0 := by simp [frobSq3, hWp]
      have z2 : frobSq3 (weylPart3 Am) = 0 := by simp [frobSq3, hWm]
      have e1 := hW Ap
      have e2 := hW Am
      rw [← htr, ht] at e2
      rw [ht] at e1
      rw [hgb]
      linarith
  · intro F _ _ _ lp lm b _
    have hd : ∀ d : Fin 3 → F, frobSq3 (diag3 d) = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
      intro d
      simp [frobSq3, diag3]
    have key : ∀ x y z : F, 0 ≤ (x + y + 2 * z) * (x + y - 2 * z) →
        2 * z ^ 2 ≤ x ^ 2 + y ^ 2 := by
      intro x y z h
      nlinarith [sq_nonneg (x - y)]
    have keyS : ∀ x y z : F, 0 < (x + y + 2 * z) * (x + y - 2 * z) →
        2 * z ^ 2 < x ^ 2 + y ^ 2 := by
      intro x y z h
      nlinarith [sq_nonneg (x - y)]
    have hg : gb4 (diag3 lp) (diag3 lm) (diag3 b) =
        (lp 0 ^ 2 + lp 1 ^ 2 + lp 2 ^ 2) + (lm 0 ^ 2 + lm 1 ^ 2 + lm 2 ^ 2) -
          2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
      unfold gb4
      rw [hd, hd, hd]
    rw [hg]
    constructor
    · rintro (h | h)
      · have k0 := key (lp 0) (lm 0) (b 0) (mul_nonneg (h 0).1 (h 0).2)
        have k1 := key (lp 1) (lm 1) (b 1) (mul_nonneg (h 1).1 (h 1).2)
        have k2 := key (lp 2) (lm 2) (b 2) (mul_nonneg (h 2).1 (h 2).2)
        linarith
      · have k0 := key (lp 0) (lm 0) (b 0) (mul_nonneg_of_nonpos_of_nonpos (h 0).1 (h 0).2)
        have k1 := key (lp 1) (lm 1) (b 1) (mul_nonneg_of_nonpos_of_nonpos (h 1).1 (h 1).2)
        have k2 := key (lp 2) (lm 2) (b 2) (mul_nonneg_of_nonpos_of_nonpos (h 2).1 (h 2).2)
        linarith
    · rintro (h | h)
      · have k0 := keyS (lp 0) (lm 0) (b 0) (mul_pos (h 0).1 (h 0).2)
        have k1 := keyS (lp 1) (lm 1) (b 1) (mul_pos (h 1).1 (h 1).2)
        have k2 := keyS (lp 2) (lm 2) (b 2) (mul_pos (h 2).1 (h 2).2)
        linarith
      · have k0 := keyS (lp 0) (lm 0) (b 0) (mul_pos_of_neg_of_neg (h 0).1 (h 0).2)
        have k1 := keyS (lp 1) (lm 1) (b 1) (mul_pos_of_neg_of_neg (h 1).1 (h 1).2)
        have k2 := keyS (lp 2) (lm 2) (b 2) (mul_pos_of_neg_of_neg (h 2).1 (h 2).2)
        linarith
  · intro F _ _ _ h c01 c02 c12
    unfold gb6KahlerCritical
    constructor
    · intro hh h01 h02 h12
      have t1 := mul_nonneg (mul_nonneg (hh 0) (hh 1)) (hh 2)
      have t2 := mul_nonneg (hh 0) (sq_nonneg c12)
      have t3 := mul_nonneg (hh 1) (sq_nonneg c02)
      have t4 := mul_nonneg (hh 2) (sq_nonneg c01)
      have t5 := mul_nonneg (mul_nonneg h01 h02) h12
      linarith
    · intro hh h01 h02 h12
      have t1 := mul_nonneg (mul_nonneg (neg_nonneg.mpr (hh 0)) (neg_nonneg.mpr (hh 1)))
        (neg_nonneg.mpr (hh 2))
      have t2 := mul_nonneg (neg_nonneg.mpr (hh 0)) (sq_nonneg c12)
      have t3 := mul_nonneg (neg_nonneg.mpr (hh 1)) (sq_nonneg c02)
      have t4 := mul_nonneg (neg_nonneg.mpr (hh 2)) (sq_nonneg c01)
      have t5 := mul_nonneg (mul_nonneg (neg_nonneg.mpr h01) (neg_nonneg.mpr h02))
        (neg_nonneg.mpr h12)
      nlinarith
  · intro F _ _ _ m
    constructor
    · intro hm
      exact (even_iff_two_dvd.mpr hm).neg_one_pow
    · intro hm
      exact (Nat.not_even_iff_odd.mp (fun he => hm he.two_dvd)).neg_one_pow
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    norm_num [gb4, frobSq3, diag3, Fin.ext_iff]
