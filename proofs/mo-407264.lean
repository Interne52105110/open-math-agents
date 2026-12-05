import OMAStatements.S_mo_407264
import Mathlib

/-!
Replacing (l, z) by (-l, -z) leaves z^2 and I*l*z unchanged, so
objective h (-l) (-z) = objective h l z, and z ↦ -z is a bijection of ℂ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have e : ∀ z : ℂ, OMA.S_mo_407264.objective h (-l) (-z) = OMA.S_mo_407264.objective h l z := by
    intro z
    have h1 : (-z) ^ 2 + Complex.I * ((-l : ℝ) : ℂ) * (-z) = z ^ 2 + Complex.I * l * z := by
      push_cast; ring
    have h2 : (-z) ^ 2 - Complex.I * ((-l : ℝ) : ℂ) * (-z) = z ^ 2 - Complex.I * l * z := by
      push_cast; ring
    rw [OMA.S_mo_407264.objective, OMA.S_mo_407264.objective, h1, h2]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by rw [← e, neg_neg]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-z, e z⟩
