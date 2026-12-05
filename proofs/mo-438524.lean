import OMAStatements.S_mo_438524
import Mathlib

/-!
For a prime p, ZMod p is a finite field, so its unit group is cyclic; a generator is a primitive root.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator
