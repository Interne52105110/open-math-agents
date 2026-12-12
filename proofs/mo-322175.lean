import OMAStatements.S_mo_322175
import Mathlib

/-!
Intersect the p-subgroup with the normalizer and use the Sylow intersection identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ h
  exact inf_eq_left.mp ((hQ.inf_normalizer_sylow P).symm.trans (inf_eq_left.mpr h))
