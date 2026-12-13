import OMAStatements.S_mo_139793
import Mathlib

/-!
Expand the automorphism on the product. Involutivity restores the last factor,
and the two adjacent images of the conjugator cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ h a u
  rw [map_mul, map_mul, map_inv, h]
  group
