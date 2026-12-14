import OMAStatements.S_mo_132059
import Mathlib

/-!
Combine the cardinality formula for Galois fields with cyclicity of finite field units.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  constructor
  · intro p _ n h
    exact GaloisField.card p n h
  · intro F _ _
    infer_instance
