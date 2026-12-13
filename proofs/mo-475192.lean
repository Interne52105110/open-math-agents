import OMAStatements.S_mo_475192
import Mathlib

/-!
Transfer both chain conditions along the finite algebra map.
Prime ideals in an Artinian ring are maximal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  have ha := IsArtinianRing.of_finite k A
  exact ⟨ha, IsNoetherianRing.of_finite k A, fun P _ => IsArtinianRing.isMaximal_of_isPrime P⟩
