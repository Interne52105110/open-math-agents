import OMAStatements.S_mo_242958
import Mathlib

/-!
A cocycle a has a.2 * X^2 = 0, so a.2 = 0; then both maps agree. A homotopy would force
the z component of y to have zero derivative (x vanishes by degree), hence be constant, but
its values at 0 and 1 are 0 and 1. Finally every polynomial is C c0 + C c1 * X plus a multiple
of X^2, via divX twice.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_242958.main := by
  have h2 : ∀ a : OMA.S_mo_242958.Source, OMA.S_mo_242958.d a = 0 → a.2 = 0 := by
    intro a ha
    have h := congrArg Prod.fst ha
    simp only [OMA.S_mo_242958.d, Prod.fst_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 X_ne_zero)
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_⟩
  · simp [OMA.S_mo_242958.f, h2 a ha]
  · rintro ⟨x, y, hx, -, -, hyx, -, -, h0, h1⟩
    obtain ⟨hs, hdt, hz, hdtz⟩ := hx
    have e := congrArg OMA.S_mo_242958.Path.dtz hyx
    simp only [OMA.S_mo_242958.diff, OMA.S_mo_242958.prod] at e
    rw [hs (by norm_num), hdt (by norm_num), hz (by norm_num), hdtz (by norm_num)] at e
    simp only [mul_zero, add_zero, sub_self] at e
    have hc := eq_C_of_derivative_eq_zero e
    have e0 := congrArg Prod.snd h0
    have e1 := congrArg Prod.snd h1
    simp only [OMA.S_mo_242958.endpoint] at e0 e1
    rw [hc, eval_C] at e0 e1
    rw [e0] at e1
    exact zero_ne_one e1
  · refine ⟨a.1.coeff 0, a.1.coeff 1, (0, a.1.divX.divX), ?_⟩
    have e1 := divX_mul_X_add a.1
    have e2 := divX_mul_X_add a.1.divX
    rw [coeff_divX, zero_add] at e2
    apply Prod.ext
    · simp only [OMA.S_mo_242958.d, Prod.fst_add]
      linear_combination -e1 - X * e2
    · simp [OMA.S_mo_242958.d, h2 a ha]
