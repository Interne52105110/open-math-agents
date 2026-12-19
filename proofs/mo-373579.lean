import OMAStatements.S_mo_373579
import Mathlib

/-!
At minus one the scalar integrand is real, whereas the principal logarithm
has imaginary part pi. Use a smooth bump equal to one at the origin.
-/

open OMA.S_mo_373579 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373579.main) := by
  intro h
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let i : Unit × Unit := ((), ())
  have hs : swap Unit = 1 := by
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [swap, Equiv.Perm.permMatrix]
  have hp : swapPower (ι := Unit) (-1) = -1 := by
    norm_num [swapPower, hs, show ((-1 : ℂ) + -1) / 2 = -1 by norm_num]
  have he := h Unit (-1) (by norm_num) 1 0 i i φ φ.contDiff φ.hasCompactSupport
  have hi (x : ℝ) : deriv φ x • inverseR (-1) (1 : (TensorMatrix Unit)ˣ) (x - 0) i i =
      ((if x = 0 then deriv φ x else -deriv φ x : ℝ) : ℂ) := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · simp [inverseR, twist, hs, hx, hx.ne, hp, Complex.real_smul]
    · simp [inverseR, twist, hs, hx, Complex.real_smul]
    · simp [inverseR, twist, hs, hx, hx.ne', not_lt.mpr hx.le, hp, Complex.real_smul]
  have hz : φ 0 = 1 := φ.eventuallyEq_one.eq_of_nhds
  unfold derivativePairing at he
  simp only [hi, integral_complex_ofReal, hz, one_smul, hs,
    Matrix.one_apply_eq, mul_one, Complex.log_neg_one] at he
  have hh := congrArg Complex.im he
  norm_num [Complex.mul_im, Complex.mul_re] at hh
