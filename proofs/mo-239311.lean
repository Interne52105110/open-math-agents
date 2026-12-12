import OMAStatements.S_mo_239311
import Mathlib

/-!
Direct computation: injectivity from the second component `b z`, the norms from
multiplicativity of the norm, and the symplectic identity by expanding real and
imaginary parts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w h
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    exact mul_left_cancel₀ hb' (congrArg Prod.snd h)
  · intro z hz
    refine ⟨?_, ?_⟩
    · change ‖(a : ℂ) * (starRingEnd ℂ) z‖ = a
      rw [norm_mul, Complex.norm_conj, hz, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_one]
    · change ‖(b : ℂ) * z‖ = b
      rw [norm_mul, hz, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_one]
  · intro u v
    unfold OMA.S_mo_239311.omegaStd OMA.S_mo_239311.omegaC OMA.S_mo_239311.discMap
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  · nlinarith
