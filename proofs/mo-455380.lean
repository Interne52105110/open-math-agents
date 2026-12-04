import OMAStatements.S_mo_455380
import Mathlib

/-!
Let `e` be the smooth function that vanishes on the nonpositive reals and is positive on the
positive reals. Take `f x = e x + e (-x)` and `g x = e x - e (-x)`. For `x > 0` they agree, for
`x ≤ 0` they are opposite, so they have the same image in the quotient. Near `0` neither
`f = g` (false at small negative `x`) nor `f = -g` (false at small positive `x`) holds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  have hr : ∀ z w : ℂ, (z = w ∨ z = -w) →
      Quotient.mk OMA.S_mo_455380.halfTurn z = Quotient.mk OMA.S_mo_455380.halfTurn w :=
    fun z w h => Quotient.sound h
  refine ⟨fun x => ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ),
    fun x => ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp
      (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp contDiff_neg)),
    Complex.ofRealCLM.contDiff.comp
      (expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp contDiff_neg)), ?_, ?_, ?_, ?_⟩
  · show ((expNegInvGlue 0 + expNegInvGlue (-0) : ℝ) : ℂ) = 0
    rw [neg_zero, expNegInvGlue.zero, add_zero, Complex.ofReal_zero]
  · show ((expNegInvGlue 0 - expNegInvGlue (-0) : ℝ) : ℂ) = 0
    rw [neg_zero, sub_self, Complex.ofReal_zero]
  · funext x
    refine hr _ _ ?_
    rcases le_or_gt x 0 with hx | hx
    · refine Or.inr ?_
      simp [expNegInvGlue.zero_of_nonpos hx]
    · refine Or.inl ?_
      simp [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx.le)]
  · rintro (h | h)
    · obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp h
      have hd : dist (-(ε / 2)) (0 : ℝ) < ε := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have h1 := hall hd
      have h0 : expNegInvGlue (-(ε / 2)) = 0 :=
        expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr (half_pos hε).le)
      have hp : 0 < expNegInvGlue (ε / 2) := expNegInvGlue.pos_of_pos (half_pos hε)
      have h2 : expNegInvGlue (-(ε / 2)) + expNegInvGlue (-(-(ε / 2))) =
          expNegInvGlue (-(ε / 2)) - expNegInvGlue (-(-(ε / 2))) := Complex.ofReal_injective h1
      rw [neg_neg, h0] at h2
      linarith
    · obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp h
      have hd : dist (ε / 2) (0 : ℝ) < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have h1 := hall hd
      have h0 : expNegInvGlue (-(ε / 2)) = 0 :=
        expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr (half_pos hε).le)
      have hp : 0 < expNegInvGlue (ε / 2) := expNegInvGlue.pos_of_pos (half_pos hε)
      have h2 : expNegInvGlue (ε / 2) + expNegInvGlue (-(ε / 2)) =
          -(expNegInvGlue (ε / 2) - expNegInvGlue (-(ε / 2))) :=
        Complex.ofReal_injective (by rw [Complex.ofReal_neg]; exact h1)
      rw [h0] at h2
      linarith
