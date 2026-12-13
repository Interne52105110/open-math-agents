import OMAStatements.S_mo_84173
import Mathlib

/-!
Expand the cyclic sum by the product rule and commute the specified
derivatives. Evaluating at the two momentum coordinates isolates the defect.
-/

open OMA.S_mo_84173 in
theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A _ X₁ X₂ P₁ P₂ h11 h12 h21 h22 hp
  have sub (D : RingDeriv A) (a b : A) :
      D.toFun (a - b) = D.toFun a - D.toFun b := by
    rw [eq_sub_iff_add_eq, ← D.map_add, sub_add_cancel]
  have jac : ∀ f g h : A,
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
          (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
            (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
          (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
            (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
          (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
            (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g) := by
    intro f g h
    simp only [nhBracket, sub, RingDeriv.map_add, RingDeriv.map_mul, h11, h12, h21, h22, hp]
    ring
  refine ⟨?_, ?_, jac, ?_⟩
  · intro f g
    unfold nhBracket
    ring
  · intro f g h
    simp only [nhBracket, RingDeriv.map_mul]
    ring
  · intro p q a b c d e i j k
    constructor
    · intro hz f
      have hh := hz f p q
      rw [jac, a, b, c, d, e, i, j, k] at hh
      have hzD (D : RingDeriv A) : D.toFun 0 = 0 := by
        have h := D.map_add 0 0
        rw [zero_add] at h
        exact add_left_cancel (show D.toFun 0 + D.toFun 0 = D.toFun 0 + 0 by
          rw [add_zero]
          exact h.symm)
      exact (sub_eq_zero.mp (show X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f) = 0 by
        simpa [hzD] using hh)).symm
    · intro he f g h
      rw [jac]
      simp [he]
