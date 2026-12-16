import OMAStatements.S_mo_256326
import Mathlib

/-!
Mathlib proves the fundamental theorem directly for variables indexed by Fin n.
Its bijectivity result holds independently of the adjoint invariant hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256326.main := by
  intro n _
  exact MvPolynomial.esymmAlgHom_fin_bijective ℂ n
