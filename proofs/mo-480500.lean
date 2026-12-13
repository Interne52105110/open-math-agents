import OMAStatements.S_mo_480500
import Mathlib

/-!
Evaluate the projection along the unit direction. Bound its square by completing a square.
-/

open OMA.S_mo_480500 in
theorem OMA.solution : type_of% @OMA.S_mo_480500.main := by
  intro θ
  have hu : proj θ (unitDir θ) = 1 := by
    change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hn : ‖unitDir θ‖ = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (unitDir θ)
    rw [Fin.sum_univ_two] at h
    change ‖unitDir θ‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 at h
    nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg (unitDir θ)]
  refine ⟨fun t => ⟨t • unitDir θ, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩, ?_, ?_⟩
  · intro x y
    rw [← map_sub]
    generalize x - y = z
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (z 0 * Real.cos θ + z 1 * Real.sin θ) ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2
    nlinarith only [sq_nonneg (z 0 * Real.sin θ - z 1 * Real.cos θ),
      congrArg (fun r => (z 0 ^ 2 + z 1 ^ 2) * r) (Real.sin_sq_add_cos_sq θ)]
  · intro x y t h
    rw [← map_sub, h, map_smul, hu, smul_eq_mul, mul_one, norm_smul, hn,
      Real.norm_eq_abs, mul_one]
