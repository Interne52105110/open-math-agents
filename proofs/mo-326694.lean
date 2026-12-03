import OMAStatements.S_mo_326694
import Mathlib

/-!
The gradient is the Riesz inverse composed with the derivative, so the chain rule gives
the derivative id + R⁻¹ B. The Riesz identity gives the pairing formula, which with the
symmetry of B gives self-adjointness, and the representation of B through J and M gives
the formula with the adjoint of J.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf A
  have hR : ∀ (φ : StrongDual ℝ E) (y : E),
      inner ℝ ((OMA.S_mo_326694.energyRiesz E).symm φ) y = φ y := by
    intro φ y
    exact InnerProductSpace.toDual_symm_apply
  have hA : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    show inner ℝ (x + (OMA.S_mo_326694.energyRiesz E).symm (B x)) y = _
    rw [inner_add_left, hR]
  refine ⟨?_, ?_, hA, ?_⟩
  · have h : HasFDerivAt (OMA.S_mo_326694.energyGradient f)
        ((OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.comp
          ((OMA.S_mo_326694.energyRiesz E).toContinuousLinearMap + B)) u :=
      ((OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt).comp u hf
    convert h using 1
    ext x
    simp [A]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    show inner ℝ (A x) y = inner ℝ x (A y)
    rw [real_inner_comm (A y) x, hA, hA, hB, real_inner_comm]
  · intro F _ _ _ J M hM
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [hA, hM, add_apply, inner_add_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
