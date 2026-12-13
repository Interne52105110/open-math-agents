import OMAStatements.S_mo_383050
import Mathlib

/-!
The action permutes rows in two identical copies. The determinant is the square of a sign.
-/

open OMA.S_mo_383050 in
theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro σ
  let τ := Equiv.prodCongrLeft (fun _ : Fin 2 => σ⁻¹)
  have he : LinearMap.toMatrix' (blockPerm σ) =
      (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ).submatrix τ id := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, Matrix.one_apply]
    change (Pi.single j 1 : Fin k × Fin 2 → ℝ) (τ i) = _
    simp only [Pi.single_apply, id_eq]
  rw [← LinearMap.det_toMatrix', he, Matrix.det_permute]
  have hs : Equiv.Perm.sign τ = 1 := by
    unfold τ
    rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]
    exact (show ∀ u : ℤˣ, u * u = 1 from fun u => by
      simpa only [Int.units_inv_eq_self] using inv_mul_cancel u) _
  simp [hs]
