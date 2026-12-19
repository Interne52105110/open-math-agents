import OMAStatements.S_mo_2897
import Mathlib

/-!
Take s = √3, a = p real and b = q (1 + i) with p^2 = (3 + s)/6 and q^2 = (3 - s)/12.
Then |a|^2 + |b|^2 = p^2 + 2 q^2 = 1, the first and third overlaps have squared modulus
4 p^2 q^2 = (9 - s^2)/18 = 1/3, and the second is (p^2 - 2 q^2)^2 = (s/3)^2 = 1/3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s ^ 2 = 3 ∧ 0 ≤ s :=
    ⟨Real.sqrt 3, Real.sq_sqrt (by norm_num), Real.sqrt_nonneg 3⟩
  have hs3 : s ≤ 3 := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p ^ 2 = (3 + s) / 6 :=
    ⟨Real.sqrt ((3 + s) / 6), Real.sq_sqrt (by linarith)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q ^ 2 = (3 - s) / 12 :=
    ⟨Real.sqrt ((3 - s) / 12), Real.sq_sqrt (by linarith)⟩
  refine ⟨⟨p, 0⟩, ⟨q, q⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply]
    linear_combination hp + 2 * hq
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination 4 * q ^ 2 * hp + 4 * ((3 + s) / 6) * hq - (1 / 18) * hs
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (p ^ 2 - 2 * q ^ 2 + s / 3) * (hp - 2 * hq) + (1 / 9) * hs
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination 4 * q ^ 2 * hp + 4 * ((3 + s) / 6) * hq - (1 / 18) * hs
