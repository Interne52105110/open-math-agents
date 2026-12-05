import OMAStatements.S_mo_225392
import Mathlib

/-!
The intersection is unfolded directly. The unipotent matrix with a 1 in the top right corner is upper
triangular of determinant one but not lower triangular. The diagonal matrix has determinant t * t⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp only [OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, OMA.S_mo_225392.torus,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  · intro h
    have h1 : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      simp [OMA.S_mo_225392.upper, Matrix.det_fin_two_of]
    rw [h] at h1
    simp [OMA.S_mo_225392.lower] at h1
  · intro t ht
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp [ht]
    · simp
    · rw [Matrix.det_fin_two_of]
      simp [ht]
    · simp
