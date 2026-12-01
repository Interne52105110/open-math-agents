import OMAStatements.S_mo_406684
import Mathlib

/-!
A Lipschitz function on the line is differentiable almost everywhere (`LipschitzWith.ae_differentiableAt_real`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_406684.main :=
  fun _ _ h => h.ae_differentiableAt_real
