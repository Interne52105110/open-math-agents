import OMAStatements.S_mo_137537
import Mathlib

/-!
Integrate the derivatives of the drift potential and the corrected
boundary term. Complete the square for both bounds. A continuous square
positive anywhere on a nondegenerate interval has positive integral.
-/

open MeasureTheory (volume) in
open intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_137537.main := by
  have young (a x y : ℝ) (ha : 0 < a) :
      y * x ≤ a / 2 * x ^ 2 + 1 / (2 * a) * y ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (a * x - y)]
  constructor
  · intro L a u c d e r hL ha hd he cd ce cr eq h0 h1
    have cc : ContinuousOn c (Set.Icc 0 L) :=
      fun x hx => (hd x hx).continuousAt.continuousWithinAt
    have vanish (f g : ℝ → ℝ) (df : ∀ x ∈ Set.Icc 0 L, HasDerivAt f (g x) x)
        (cg : ContinuousOn g (Set.Icc 0 L)) (hf : f L = f 0) :
        (∫ x in (0 : ℝ)..L, g x) = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (f := f) _ (cg.intervalIntegrable_of_Icc hL), hf, sub_self]
      rwa [Set.uIcc_of_le hL]
    have drift : (∫ x in (0 : ℝ)..L, u * d x * c x) = 0 := by
      refine vanish (fun x => u / 2 * c x ^ 2) _ ?_ ((continuousOn_const.mul cd).mul cc)
        (by simp [h0, h1])
      intro x hx
      refine (((hd x hx).pow 2).const_mul (u / 2)).congr_deriv ?_
      ring
    have i1 : IntervalIntegrable (fun x => d x ^ 2) volume 0 L :=
      (cd.pow 2).intervalIntegrable_of_Icc hL
    have i2 : IntervalIntegrable (fun x => a * c x ^ 2) volume 0 L :=
      (continuousOn_const.mul (cc.pow 2)).intervalIntegrable_of_Icc hL
    have ir : IntervalIntegrable (fun x => r x * c x) volume 0 L :=
      (cr.mul cc).intervalIntegrable_of_Icc hL
    have en : (∫ x in (0 : ℝ)..L, d x ^ 2) + a * (∫ x in (0 : ℝ)..L, c x ^ 2) =
        ∫ x in (0 : ℝ)..L, r x * c x := by
      rw [← integral_const_mul, ← integral_add i1 i2, ← sub_eq_zero,
        ← integral_sub (i1.add i2) ir]
      refine vanish (fun x => d x * c x - u / 2 * c x ^ 2) _ ?_
        (((cd.pow 2).add (continuousOn_const.mul (cc.pow 2))).sub (cr.mul cc))
        (by simp [h0, h1])
      intro x hx
      refine (((he x hx).mul (hd x hx)).sub (((hd x hx).pow 2).const_mul (u / 2))).congr_deriv ?_
      norm_num
      linear_combination -c x * (eq x hx)
    refine ⟨drift, en, ?_, ?_⟩
    · have h := integral_mono_on hL ir
        (show IntervalIntegrable (fun x => a / 2 * c x ^ 2 + 1 / (2 * a) * r x ^ 2) volume 0 L
          from ((continuousOn_const.mul (cc.pow 2)).add
            (continuousOn_const.mul (cr.pow 2))).intervalIntegrable_of_Icc hL)
        (fun x _ => young a (c x) (r x) ha)
      rw [integral_add (f := fun x => a / 2 * c x ^ 2) (g := fun x => 1 / (2 * a) * r x ^ 2)
        ((continuousOn_const.mul (cc.pow 2)).intervalIntegrable_of_Icc hL)
        ((continuousOn_const.mul (cr.pow 2)).intervalIntegrable_of_Icc hL),
        integral_const_mul, integral_const_mul] at h
      linarith
    · intro hr x hx
      by_contra hn
      have hl : 0 < L := lt_of_le_of_ne hL (by
        intro h
        have : x = 0 := by obtain ⟨_, _⟩ := hx; linarith
        exact hn (this ▸ h0))
      have hp := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
        (continuousOn_const (c := (0 : ℝ))) (cc.pow 2) (fun y _ => sq_nonneg (c y))
        ⟨x, hx, sq_pos_of_ne_zero hn⟩
      simp only [integral_zero] at hp
      have hz : (∫ y in (0 : ℝ)..L, r y * c y) = 0 := by
        apply Eq.trans (integral_congr (g := fun _ => (0 : ℝ)) ?_) (by simp)
        rw [Set.uIcc_of_le hL]
        intro y hy
        simp [hr y hy]
      have hd0 : 0 ≤ ∫ y in (0 : ℝ)..L, d y ^ 2 := integral_nonneg hL (fun _ _ => sq_nonneg _)
      exact (add_pos_of_nonneg_of_pos hd0 (mul_pos ha hp)).ne' (en.trans hz)
  · intro H n m b f a M c ha hb hf he
    rw [hb c] at he
    have h := (le_abs_self _).trans hf
    rw [div_eq_mul_one_div (M ^ 2)]
    linarith [young a (n c) M ha]
