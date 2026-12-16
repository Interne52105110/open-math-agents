import OMAStatements.S_mo_87132
import Mathlib

/-!
The tensor unit equivalence identifies the target with the polynomial ring.
A quotient of a finite dimensional subspace cannot surject linearly onto it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  rintro k _ V _ _ _ Z B ⟨e⟩
  let u := (TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k
  exact Polynomial.not_finite (R := k)
    (Module.Finite.of_surjective (e.trans u).toLinearMap (e.trans u).surjective)
