import OMAStatements.S_mo_315400
import Mathlib

/-! The character is `z ∘ v`. Uniqueness: `t * (s (v t))⁻¹` lies in the kernel of `v`, so
`μ t = μ (s (v t)) = z (v t)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_315400.main := by
  intro L T _ _ v s hvs z
  refine ⟨z.comp v, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [MonoidHom.comp_apply, ht, map_one]
  · intro x
    rw [MonoidHom.comp_apply, hvs]
  · rintro μ ⟨h1, h2⟩
    refine MonoidHom.ext fun t => ?_
    have hk : v (t * (s (v t))⁻¹) = 1 := by
      rw [map_mul, map_inv, hvs, mul_inv_cancel]
    have h3 := h1 _ hk
    rw [map_mul, map_inv, h2, mul_inv_eq_one] at h3
    rw [MonoidHom.comp_apply, h3]
