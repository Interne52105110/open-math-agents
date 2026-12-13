import OMAStatements.S_mo_102831
import Mathlib

/-!
Expand transpose and determinant on products, then reassociate the factors.
-/

open OMA.S_mo_102831 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_102831.main := by
  intro R _ d g g₁ g₂ S M U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp [IsSymm, congAct, h.eq, mul_assoc]
  · simp [congAct]
  · simp [congAct, mul_assoc]
  · simp only [congAct, det_mul, det_transpose]
    ring
  · simp [IsSymm]
  · simp [congAct, mul_assoc]
  · intro h
    rw [transpose_mul, mul_assoc, ← mul_assoc U, h, one_mul]
