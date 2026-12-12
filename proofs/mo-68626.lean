import OMAStatements.S_mo_68626
import Mathlib

/-!
Mathlib shows that Laurent polynomials are the localization of `R[X]` away from `X`;
uniqueness of localizations gives the ring isomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_68626.main := by
  intro R _
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial R))
    (Localization.Away (Polynomial.X : Polynomial R)) (LaurentPolynomial R)).toRingEquiv⟩
