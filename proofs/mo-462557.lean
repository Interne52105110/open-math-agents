import OMAStatements.S_mo_462557
import Mathlib

/-!
Extend a vertical edge and a body diagonal beyond both ends.
Two broken lines joining their ends cover the four remaining corners.
-/

open OMA.S_mo_462557 in
theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  let v : Fin 7 → Point :=
    ![(0, 0, -3/2), (0, 0, 5/2), (0, 3, -2), (2, -1, 2),
      (-1, 2, -1), (3, 0, 3), (0, 0, -3/2)]
  refine ⟨v, rfl, ?_, ?_, ?_⟩
  · unfold v
    decide +kernel
  · unfold v
    decide +kernel
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · refine ⟨0, 3/8, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨0, 5/8, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨3, 2/3, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨1, 1/3, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨5, 2/3, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨3, 1/3, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨2, 1/2, ?_⟩
    unfold v
    decide +kernel
  · refine ⟨4, 1/2, ?_⟩
    unfold v
    decide +kernel
