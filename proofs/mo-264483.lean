import OMAStatements.S_mo_264483
import Mathlib

/-!
Expand both coordinates and the determinant. Testing on the two basis
vectors recovers the determinant from the area form.
-/

open OMA.S_mo_264483 in
theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R _
  have h (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    simp only [areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  refine ⟨h, fun A => ⟨?_, ?_⟩, ?_⟩
  · intro p
    have e := p ![1, 0] ![0, 1]
    rw [h] at e
    simpa [areaForm] using e
  · intro e v w
    rw [h, e, one_mul]
  · intro A v w
    rw [h, A.property, one_mul]
