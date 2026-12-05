import OMAStatements.S_mo_309658
import Mathlib

/-!
Rank is invariant under multiplication by invertible matrices, which gives one direction.
Conversely, by the rank normal form both matrices are equivalent to a block matrix
`fromBlocks 1 0 0 0` reindexed by some equivalences `e`, `e'`; when the ranks agree these
two reindexings differ by a permutation of `Fin d`, which is realised by conjugation with a
permutation matrix.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309658.main := by
  intro d _ C C' _ _
  constructor
  · rintro ⟨A, B, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units _),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units _)]
  · intro h
    obtain ⟨V, U, e, ⟨uV, rfl⟩, ⟨uU, rfl⟩, hN⟩ := Matrix.exists_rank_normal_form C
    have h2 := Matrix.exists_rank_normal_form C'
    rw [← h] at h2
    obtain ⟨V', U', e', ⟨uV', rfl⟩, ⟨uU', rfl⟩, hN'⟩ := h2
    have hsub : ∀ (τ : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ),
        τ.toPEquiv.toMatrix * M * τ.symm.toPEquiv.toMatrix = M.submatrix τ τ := by
      intro τ M
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      rfl
    let σ : Equiv.Perm (Fin d) := e.trans e'.symm
    have hPQ : σ.toPEquiv.toMatrix * σ.symm.toPEquiv.toMatrix = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have := hsub σ 1
      rwa [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
    have hQP : σ.symm.toPEquiv.toMatrix * σ.toPEquiv.toMatrix = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have := hsub σ.symm 1
      rwa [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
    set P : Matrix (Fin d) (Fin d) ℝ := σ.toPEquiv.toMatrix with hP
    set Q : Matrix (Fin d) (Fin d) ℝ := σ.symm.toPEquiv.toMatrix with hQ
    have hX : (Matrix.fromBlocks 1 0 0 0 : Matrix _ _ ℝ).submatrix e e =
        ((Matrix.fromBlocks 1 0 0 0 : Matrix _ _ ℝ).submatrix e' e').submatrix σ σ := by
      ext i j
      simp [σ]
    have key : (uV' : Matrix (Fin d) (Fin d) ℝ) * C' * uU' = Q * (uV * C * uU) * P := by
      rw [hN', hN, hX, ← hsub σ, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQP,
        Matrix.one_mul, Matrix.mul_assoc, hQP, Matrix.mul_one]
    obtain ⟨uP, huP, huQ⟩ : ∃ u : (Matrix (Fin d) (Fin d) ℝ)ˣ, (u : Matrix (Fin d) (Fin d) ℝ) = P ∧
        ((u⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) = Q :=
      ⟨⟨P, Q, hPQ, hQP⟩, rfl, rfl⟩
    refine ⟨uV'⁻¹ * uP⁻¹ * uV, (uU * uP * uU'⁻¹)⁻¹, ?_⟩
    rw [inv_inv]
    simp only [Units.val_mul]
    rw [huP, huQ]
    calc C' = (↑uV'⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (uV' * C' * uU') * ↑uU'⁻¹ := by
          simp [Matrix.mul_assoc]
      _ = (↑uV'⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (Q * (uV * C * uU) * P) * ↑uU'⁻¹ := by
          rw [key]
      _ = _ := by simp only [Matrix.mul_assoc]
