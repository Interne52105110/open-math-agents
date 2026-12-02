import OMAStatements.S_mo_140084
import Mathlib

open OMA.S_mo_140084 Real

/-!
`F x` is the fractional part of `x` for every real `x`: `-exp (-2πi x) = exp (i (π - 2π {x}))`, and
`π - 2π {x}` lies in `(-π, π]`, so the principal logarithm is `i (π - 2π {x})`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140084.main := by
  intro a b f
  have h : ∀ x : ℝ, F x = ((Int.fract x : ℝ) : ℂ) := fun x => by
    have hf := Int.fract_nonneg x
    have hf' := Int.fract_lt_one x
    have hx : (x : ℂ) = (⌊x⌋ : ℂ) + ((Int.fract x : ℝ) : ℂ) := by
      exact_mod_cast (Int.floor_add_fract x).symm
    have e : -Complex.exp (-2 * Complex.I * π * x) =
        Complex.exp (((π - 2 * π * Int.fract x : ℝ) : ℂ) * Complex.I) := by
      rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊x⌋, ?_⟩
      push_cast
      linear_combination (-2 * (π : ℂ) * Complex.I) * hx
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    rw [F, e, Complex.log_exp (by simp; nlinarith [pi_pos]) (by simp; nlinarith [pi_pos]),
      mul_comm, mul_assoc, Complex.I_mul_I]
    push_cast
    field_simp
    ring
  simp only [h]
