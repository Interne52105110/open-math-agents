import OMAStatements.S_mo_412501
import Mathlib

/-!
Constant polynomials show that evaluation at `0` is surjective, and it is equivariant because
`b + a X` takes the value `b` at `0`. The fibre action does not depend on `a`, so an equivariant
section `f` would satisfy `sectionAction 0 0 (f v) = sectionAction 1 0 (f v)`, that is
`X * (f v).2 = 0`, hence `(f v).2 = 0`. For `v = (0, 1)` this contradicts `(f v).2 (0) = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨(Polynomial.C v.1, Polynomial.C v.2), ?_⟩
    simp [OMA.S_mo_412501.evaluate]
  · intro a b s
    simp [OMA.S_mo_412501.evaluate, OMA.S_mo_412501.sectionAction,
      OMA.S_mo_412501.fiberAction]
  · rintro ⟨f, hf, heq⟩
    have h0 := heq 0 0 (0, 1)
    have h1 := heq 1 0 (0, 1)
    have h2 : OMA.S_mo_412501.sectionAction 0 0 (f (0, 1)) =
        OMA.S_mo_412501.sectionAction 1 0 (f (0, 1)) := h0.symm.trans h1
    have h3 := congrArg Prod.fst h2
    have h5 : (f ((0 : ℂ), (1 : ℂ))).1 +
        (Polynomial.C 0 + Polynomial.C 0 * Polynomial.X) * (f (0, 1)).2 =
        (f (0, 1)).1 + (Polynomial.C 0 + Polynomial.C 1 * Polynomial.X) * (f (0, 1)).2 := h3
    rw [Polynomial.C_0, Polynomial.C_1, zero_mul, zero_add, zero_mul, add_zero, one_mul,
      zero_add] at h5
    have h8 : (f ((0 : ℂ), (1 : ℂ))).1 + 0 =
        (f (0, 1)).1 + Polynomial.X * (f (0, 1)).2 := by
      rw [add_zero]
      exact h5
    have h4 : Polynomial.X * (f ((0 : ℂ), (1 : ℂ))).2 = 0 := (add_left_cancel h8).symm
    have hq : (f ((0 : ℂ), (1 : ℂ))).2 = 0 :=
      (mul_eq_zero.mp h4).resolve_left Polynomial.X_ne_zero
    have h6 := congrArg Prod.snd (hf (0, 1))
    have h7 : (f ((0 : ℂ), (1 : ℂ))).2.eval 0 = 1 := h6
    rw [hq, Polynomial.eval_zero] at h7
    exact zero_ne_one h7
