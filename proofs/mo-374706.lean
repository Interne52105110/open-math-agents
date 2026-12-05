import OMAStatements.S_mo_374706
import Mathlib

/-!
Mathlib proves that a continuous ring endomorphism of the complex numbers is ℝ-linear, hence a real
algebra homomorphism, hence the identity or complex conjugation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  exact Complex.ringHom_eq_id_or_conj_of_continuous hf
