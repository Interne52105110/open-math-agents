import OMAStatements.S_mo_475124
import Mathlib

/-!
Mean and variance of the real Gaussian law, as in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_475124.main :=
  fun _ _ => ⟨ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.variance_id_gaussianReal⟩
