import OMAStatements.S_mo_345725
import Mathlib

/-!
A nonzero vector space is faithfully flat. A finite type rational algebra
is countable as a quotient of a countable polynomial ring, so it cannot contain the reals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345725.main := by
  refine ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, ?_⟩
  rintro B _ _ _ h ⟨f⟩
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have : Countable (MvPolynomial (Fin n) ℚ) := by
    change Countable (AddMonoidAlgebra ℚ (Fin n →₀ ℕ))
    exact Function.Injective.countable AddMonoidAlgebra.coeff_injective
  have : Countable B := hg.countable
  exact not_countable f.injective.countable
