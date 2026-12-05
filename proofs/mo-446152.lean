import OMAStatements.S_mo_446152
import Mathlib

/-!
Lower bound: for any admissible g with M = ‖g‖_∞, a.e. |g| ≤ M, so s + M < |f x| forces
s < |f x - g x|, and the term of the infimum at g dominates the term at M (if M = ∞ then
t M = ∞ as t > 0). Upper bound: for M = ∞ the term is ∞; for finite M take g = f clamped to
[-M, M]; then ‖g‖_∞ ≤ M and s < |f - g| forces s + M < |f|.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_446152.main := by
  intro α _ μ t ht f hf
  apply le_antisymm
  · apply le_iInf
    intro M
    rcases eq_or_ne M ⊤ with hM | hM
    · rw [hM, ENNReal.mul_top ht.ne', top_add]
      exact le_top
    · have hm0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      refine (iInf_le _ ⟨fun x => max (-M.toReal) (min (f x) M.toReal),
        aemeasurable_const.max (hf.min aemeasurable_const)⟩).trans ?_
      rw [add_comm]
      refine add_le_add ?_ ?_
      · refine mul_le_mul' le_rfl ?_
        rw [eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_enorm_bound
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_le_ofReal
          (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)).trans
          (ENNReal.ofReal_toReal hM).le
      · refine iSup₂_mono fun s _ => mul_le_mul' le_rfl (measure_mono fun x hx => ?_)
        have hx' : s < ENNReal.ofReal |f x - max (-M.toReal) (min (f x) M.toReal)| := hx
        show s + M < ENNReal.ofReal |f x|
        have hsT : s ≠ ⊤ := ne_top_of_lt hx'
        rw [← ENNReal.ofReal_toReal hsT,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg] at hx'
        rw [← ENNReal.ofReal_toReal hsT, ← ENNReal.ofReal_toReal hM,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hm0,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg ENNReal.toReal_nonneg hm0)]
        have ha : 0 ≤ s.toReal := ENNReal.toReal_nonneg
        rcases le_or_gt (f x) M.toReal with h1 | h1
        · rcases le_or_gt (-M.toReal) (f x) with h2 | h2
          · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero] at hx'
            linarith
          · rw [min_eq_left h1, max_eq_left h2.le,
              abs_of_neg (show f x - -M.toReal < 0 by linarith)] at hx'
            linarith [neg_abs_le (f x)]
        · rw [min_eq_right h1.le, max_eq_right (show -M.toReal ≤ M.toReal by linarith),
            abs_of_pos (show (0 : ℝ) < f x - M.toReal by linarith)] at hx'
          linarith [le_abs_self (f x)]
  · apply le_iInf
    rintro ⟨g, _⟩
    refine (iInf_le _ (eLpNorm g ⊤ μ)).trans ?_
    rcases eq_or_ne (eLpNorm g ⊤ μ) ⊤ with hMt | hMt
    · rw [hMt, ENNReal.mul_top ht.ne', top_add, add_top]
    · rw [add_comm]
      refine add_le_add ?_ le_rfl
      have hb : ∀ᵐ y ∂μ, ‖g y‖ₑ ≤ eLpNorm g ⊤ μ := by
        rw [eLpNorm_exponent_top]
        exact ae_le_eLpNormEssSup
      refine iSup₂_mono fun s _ => mul_le_mul' le_rfl (measure_mono_ae ?_)
      refine hb.mono fun x hx hxA => ?_
      have hxA' : s + eLpNorm g ⊤ μ < ENNReal.ofReal |f x| := hxA
      show s < ENNReal.ofReal |f x - g x|
      rw [Real.enorm_eq_ofReal_abs] at hx
      have h2 : ENNReal.ofReal |f x| ≤ ENNReal.ofReal |f x - g x| + eLpNorm g ⊤ μ :=
        (ENNReal.ofReal_le_ofReal (by linarith [abs_sub_abs_le_abs_sub (f x) (g x)])).trans
          (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hx))
      exact (ENNReal.add_lt_add_iff_right hMt).1 (hxA'.trans_le h2)
