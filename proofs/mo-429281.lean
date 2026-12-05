import OMAStatements.S_mo_429281
import Mathlib

/-!
The identity of the line is smooth with identity derivative, the zero-dimensional model has rank
`0 < 1`, a finite discrete space is a smooth manifold over the trivial model, and the constant map
`0` on it is smooth with image `{0}`; its derivative is injective because the tangent spaces are
trivial. A diffeomorphism is in particular a bijection, so the cardinalities must agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429281.main := by
  intro f
  refine ⟨contMDiff_id, fun x _ => ?_, ?_,
    fun n => ⟨IsManifold.of_discreteTopology _, fun _ => 0, contMDiff_of_discreteTopology,
      fun x a b _ => Subsingleton.elim (α := Fin 0 → ℝ) a b, ?_⟩, ?_⟩
  · have h : mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) f x =
        ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [h]
    intro y
    exact ⟨y, rfl⟩
  · show Module.finrank ℝ (Fin 0 → ℝ) < Module.finrank ℝ ℝ
    simp
  · show Set.range (fun _ : Fin (n + 1) => (0 : ℝ)) = (id : ℝ → ℝ) ⁻¹' {0}
    rw [Set.range_const, Set.preimage_id]
  · rintro m n hmn ⟨e⟩
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin, Fintype.card_fin] at h
    omega
