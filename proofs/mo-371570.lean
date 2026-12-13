import OMAStatements.S_mo_371570
import Mathlib

/-!
In degree and genus one the single insertion of index two contributes
a nonzero vacuum correction from the fourth Bernoulli number.
-/

open OMA.S_mo_371570 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371570.main) := by
  intro h
  have e := h 1 1 [1] [2] (by decide) (by decide) (by simp) rfl rfl
  norm_num [connectedGW, disconnectedGW, Finset.sum_range_one, hookCharacterProduct,
    profileFactor, vacuumCoefficient, bernoulli, bernoulli'_four, Nat.factorial] at e
