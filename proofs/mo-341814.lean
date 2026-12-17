import OMAStatements.S_mo_341814
import Mathlib

/-!
Keep the integer data and take the real transition to be one.
Rescaling the first chart absorbs the original transition.
-/

open OMA.S_mo_341814 in
theorem OMA.solution : type_of% @OMA.S_mo_341814.main := by
  have h : ∀ L : LineBundleData ℂ, HasRealStructure L := by
    intro L
    refine ⟨⟨L.aWeight, L.bWeight, 1, L.aPower, L.bPower, L.equivariant⟩,
      L.transition, 1, 0, 0, ?_⟩
    simp [complexify]
  exact ⟨h, h hodgeLine⟩
