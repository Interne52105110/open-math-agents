import OMAStatements.S_mo_345287
import Mathlib

/-!
The single coefficients at two different units have the same total.
-/

open OMA.S_mo_345287 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro h
  have he := h (a₁ := Finsupp.single (1 : ℂˣ) (1 : ℤ))
    (a₂ := Finsupp.single (-1 : ℂˣ) (1 : ℤ)) (by simp [ccMap])
  have := DFunLike.congr_fun he (1 : ℂˣ)
  simp at this
