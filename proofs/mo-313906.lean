import OMAStatements.S_mo_313906
import Mathlib

/-!
The involution interchanges the two summands. Expand both Jordan products using central scalars and associativity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  unfold OMA.S_mo_313906.jmul
  refine ⟨?_, by rw [add_comm], ?_⟩
  · intro hx hy
    simp only [IsSelfAdjoint, star_smul, star_trivial, star_add, star_mul, hx.star_eq,
      hy.star_eq, add_comm]
  · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, smul_add]
    abel
