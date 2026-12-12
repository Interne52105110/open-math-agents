import OMAStatements.S_mo_460455
import Mathlib

/-!
Apply spectral invariance under unit conjugation.
The two conjugate-linear factors compose to a linear isometry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    exact spectrum.units_conjugate (R := ℂ) (u := u) (a := a)
  · intro H _ _ u J
    exact ⟨(J.trans u).trans (J.trans u), fun _ => rfl⟩
