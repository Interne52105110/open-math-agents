import OMAStatements.S_mo_479591
import Mathlib

/-!
Take x to be the unit circle traversed once and y the unit circle traversed twice on [0, 1], and
the form -x2 dx1 + x1 dx2. Both loops are smooth, 1-periodic, and have the same image. Along the
loop s -> (cos (c s), sin (c s)) the integrand is the constant c, so the two loop integrals are
2 pi and 4 pi, whose absolute values differ.
-/

private lemma mo_479591_deriv (c s : ℝ) :
    deriv (fun t : ℝ => (Real.cos (c * t), Real.sin (c * t))) s =
      (-Real.sin (c * s) * (c * 1), Real.cos (c * s) * (c * 1)) :=
  (((hasDerivAt_id' s).const_mul c).cos.prodMk ((hasDerivAt_id' s).const_mul c).sin).deriv

private lemma mo_479591_int (c : ℝ) :
    ∫ s in (0 : ℝ)..1, (-(Real.sin (c * s)) *
        (deriv (fun t : ℝ => (Real.cos (c * t), Real.sin (c * t))) s).1 +
      Real.cos (c * s) * (deriv (fun t : ℝ => (Real.cos (c * t), Real.sin (c * t))) s).2) = c := by
  have hfun : (fun s : ℝ => -(Real.sin (c * s)) *
        (deriv (fun t : ℝ => (Real.cos (c * t), Real.sin (c * t))) s).1 +
      Real.cos (c * s) * (deriv (fun t : ℝ => (Real.cos (c * t), Real.sin (c * t))) s).2) =
      fun _ => c := by
    funext s
    rw [mo_479591_deriv]
    show -(Real.sin (c * s)) * (-Real.sin (c * s) * (c * 1)) +
      Real.cos (c * s) * (Real.cos (c * s) * (c * 1)) = c
    have h1 := Real.sin_sq_add_cos_sq (c * s)
    linear_combination c * h1
  rw [hfun, intervalIntegral.integral_const, sub_zero, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  refine ⟨fun s => (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)),
    fun s => (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s)),
    ?_, ?_, ?_, ?_, ?_, fun p => -p.2, fun p => p.1, ?_, ?_, ?_⟩
  · exact ContDiff.prodMk (ContDiff.cos (contDiff_const.mul contDiff_id))
      (ContDiff.sin (contDiff_const.mul contDiff_id))
  · exact ContDiff.prodMk (ContDiff.cos (contDiff_const.mul contDiff_id))
      (ContDiff.sin (contDiff_const.mul contDiff_id))
  · intro s
    show (Real.cos (2 * Real.pi * (s + 1)), Real.sin (2 * Real.pi * (s + 1))) =
      (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    show (Real.cos (4 * Real.pi * (s + 1)), Real.sin (4 * Real.pi * (s + 1))) =
      (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s))
    rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      show (Real.cos (4 * Real.pi * (s / 2)), Real.sin (4 * Real.pi * (s / 2))) =
        (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))
      rw [show 4 * Real.pi * (s / 2) = 2 * Real.pi * s by ring]
    · rintro ⟨s, hs, rfl⟩
      by_cases h : 2 * s ≤ 1
      · refine ⟨2 * s, ⟨by linarith [hs.1], h⟩, ?_⟩
        show (Real.cos (2 * Real.pi * (2 * s)), Real.sin (2 * Real.pi * (2 * s))) =
          (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s))
        rw [show 2 * Real.pi * (2 * s) = 4 * Real.pi * s by ring]
      · refine ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
        show (Real.cos (2 * Real.pi * (2 * s - 1)), Real.sin (2 * Real.pi * (2 * s - 1))) =
          (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s))
        rw [show 2 * Real.pi * (2 * s - 1) = 4 * Real.pi * s - 2 * Real.pi by ring,
          Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · exact contDiff_snd.neg
  · exact contDiff_fst
  · intro hcon
    have e1 := mo_479591_int (2 * Real.pi)
    have e2 := mo_479591_int (4 * Real.pi)
    have hcon' : |2 * Real.pi| = |4 * Real.pi| :=
      (congrArg abs e1).symm.trans (hcon.trans (congrArg abs e2))
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at hcon'
    linarith [Real.pi_pos]
