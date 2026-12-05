import OMAStatements.S_mo_374386
import Mathlib

/-!
(1) Rescale the chosen representative of a line to norm r by a positive real scalar.
(2) Two representatives of the same line differ by a scalar a; equal norms force |a| = 1,
so a = exp (arg a * I).
(3) Since Re <z,u> = Re <z,v> = 0, the product <u,z><z,v> is real, so the second term of fs
has imaginary part zero, and the first gives Im <u,v> / r^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374386.main := by
  intro n r hr
  refine ⟨?_, ?_, ?_⟩
  · intro L
    have hx : L.rep ≠ 0 := L.rep_nonzero
    have hxn : 0 < ‖L.rep‖ := norm_pos_iff.mpr hx
    have hc : ((r / ‖L.rep‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hr hxn).ne'
    refine ⟨((r / ‖L.rep‖ : ℝ) : ℂ) • L.rep, smul_ne_zero hc hx, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hxn),
        div_mul_cancel₀ r hxn.ne']
    · calc Projectivization.mk ℂ (((r / ‖L.rep‖ : ℝ) : ℂ) • L.rep) (smul_ne_zero hc hx)
            = Projectivization.mk ℂ L.rep hx :=
              (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, rfl⟩
        _ = L := L.mk_rep
  · intro z w hz hw hzn hwn
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a, ha⟩
      have h1 : ‖a‖ = 1 := by
        have h2 := congrArg norm ha
        rw [norm_smul, hzn, hwn] at h2
        exact (mul_eq_right₀ hr.ne').mp h2
      have he : Complex.exp (Complex.arg a * Complex.I) = a := by
        have h3 := Complex.norm_mul_exp_arg_mul_I a
        rwa [h1, Complex.ofReal_one, one_mul] at h3
      exact ⟨Complex.arg a, by rw [he, ha]⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, ht⟩
  · intro z u v hz hu hv
    unfold OMA.S_mo_374386.fs
    rw [hz]
    have hc : inner ℂ u z = (starRingEnd ℂ) (inner ℂ z u) := (inner_conj_symm u z).symm
    have hP : inner ℂ u z * inner ℂ z v
        = (((inner ℂ z u).im * (inner ℂ z v).im : ℝ) : ℂ) := by
      rw [hc]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hu, hv, Complex.ofReal_re]
        ring
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hu, hv, Complex.ofReal_im]
        ring
    rw [hP, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.sub_im,
      Complex.ofReal_im, Complex.div_ofReal_im, sub_zero, mul_div_assoc',
      eq_div_iff (by positivity)]
    ring
