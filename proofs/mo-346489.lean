import OMAStatements.S_mo_346489
import Mathlib

/-!
Explicit pair on 6 vertices: G has edges 02 03 04 05 14 15 23 (degrees 4,2,2,2,2,2) and H has
edges 02 04 05 12 14 15 23 (degrees 3,3,3,1,2,2). An explicit invertible rational matrix P
satisfies L_H = P L_G P⁻¹, so the characteristic polynomials agree (charpoly (A B) = charpoly (B A)).
The graphs are not isomorphic: vertex 3 of H has the single neighbour 2, while every vertex of G
has at least two neighbours.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  have main : ∀ (G H : SimpleGraph (Fin 6)) [DecidableRel G.Adj] [DecidableRel H.Adj]
      (P Pi : Matrix (Fin 6) (Fin 6) ℚ), H.lapMatrix ℚ = P * (G.lapMatrix ℚ * Pi) → Pi * P = 1 →
      (G.lapMatrix ℚ).charpoly = (H.lapMatrix ℚ).charpoly := by
    intro G H _ _ P Pi h1 h2
    rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
  have noiso : ∀ (G H : SimpleGraph (Fin 6)), (∀ v u : Fin 6, ∃ w, w ≠ u ∧ G.Adj v w) →
      (∀ w, H.Adj 3 w → w = 2) → IsEmpty (G ≃g H) := by
    intro G H hG hH
    refine ⟨fun φ => ?_⟩
    obtain ⟨w, hw, hadj⟩ := hG (φ.symm 3) (φ.symm 2)
    have h := (φ.map_adj_iff).2 hadj
    rw [φ.apply_symm_apply] at h
    have h2 := hH _ h
    exact hw (by rw [← h2, φ.symm_apply_apply])
  refine ⟨SimpleGraph.fromRel (fun i j : Fin 6 =>
      (i.1, j.1) ∈ [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]),
    SimpleGraph.fromRel (fun i j : Fin 6 =>
      (i.1, j.1) ∈ [(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3)]),
    inferInstance, inferInstance, ?_, ?_⟩
  · exact @main _ _ _ _
      !![0, -3, -1, 0, 1, 1; -2, 1, 1, 0, -1, -1; 1, -1, -1, -1, 0, 0;
        -1, 1, -1, -1, 0, 0; 0, 0, 0, 0, 0, -2; 0, 0, 0, 0, -2, 0]
      !![-1/4, -1/4, 1/4, -1/4, 0, 0; -1/4, -1/4, -1/4, 1/4, 0, 0;
        -1/4, 3/4, 3/4, -3/4, -1/2, -1/2; 1/4, -3/4, -5/4, 1/4, 1/2, 1/2;
        0, 0, 0, 0, 0, -1/2; 0, 0, 0, 0, -1/2, 0]
      (by decide +kernel) (by decide +kernel)
  · exact noiso _ _ (by decide) (by decide)
