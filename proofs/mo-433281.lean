import OMAStatements.S_mo_433281
import Mathlib

/-!
The statement is false without finiteness. Take the exterior algebra `C` of `ℕ →₀ ℚ` (the Clifford
algebra of the zero form) acting on itself. Then `C →ₗ[C] C` has the same rank as `C`, which is
infinite, while by Erdos-Kaplansky the dual of `C` has strictly larger rank, so no linear
equivalence can exist.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  obtain ⟨e, -⟩ := h ℚ (ℕ →₀ ℚ) 0 (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ)))
  have h1 := e.rank_eq
  have h2 := (LinearMap.ringLmapEquivSelf (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) ℚ
    (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ)))).rank_eq
  have h3 : Cardinal.aleph0 ≤ Module.rank ℚ (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) := by
    have hi : Function.Injective (ExteriorAlgebra.ι ℚ : (ℕ →₀ ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (ℕ →₀ ℚ)) :=
      ExteriorAlgebra.ι_leftInverse.injective
    have := LinearMap.rank_le_of_injective _ hi
    rw [rank_finsupp_self', Cardinal.mk_nat] at this
    exact this
  have h4 := rank_lt_rank_dual h3
  rw [← h2, ← h1] at h4
  exact lt_irrefl _ h4
