import OMAStatements.S_mo_324789
import Mathlib

/-!
The contraction equivalence realizes rank-one endomorphisms.
Both spaces in the second assertion have dimension equal to the fourth power.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  refine ⟨⟨dualTensorHomEquiv k V V, fun φ v w =>
    dualTensorHom_apply φ w v⟩, ?_⟩
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  simp only [Module.finrank_tensorProduct, Module.End, Module.Dual, Module.finrank_linearMap,
    Module.finrank_self, mul_one]
