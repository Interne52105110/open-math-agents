import OMAStatements.S_mo_379382
import Mathlib

/-!
Forward: b^2-4ac = (2ar+b)^2 - 4a(ar^2+br+c). Backward: take r = -b/(2a), and use a * a⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (2*a*r+b) * h2 - 4*a*h1
  · intro h
    refine ⟨-b/(2*a), ?_, ?_⟩
    · linear_combination (-(a⁻¹/4)) * h + ((1/4)*b^2*a⁻¹ - c) * hinv
    · linear_combination (-b) * hinv
