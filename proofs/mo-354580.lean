import OMAStatements.S_mo_354580
import Mathlib

/-!
The decomposition is `v = (v + σ v) / 2 + (v - σ v) / 2`; the first summand is fixed by `σ` and
the second is negated, because `σ (σ v) = v`. If `v = a + b` with `σ a = a` and `σ b = -b`, then
`σ v = a - b`, so `a = (v + σ v) / 2` and `b = (v - σ v) / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354580.main := by
  intro V _ _ σ hσ v
  have hσσ : ∀ w, σ (σ w) = w := fun w => by
    have h := LinearMap.congr_fun hσ w
    simpa using h
  refine ⟨((1 / 2 : ℂ) • (v + σ v), (1 / 2 : ℂ) • (v - σ v)), ⟨?_, ?_, ?_⟩, ?_⟩
  · show σ ((1 / 2 : ℂ) • (v + σ v)) = (1 / 2 : ℂ) • (v + σ v)
    simp only [map_smul, map_add, hσσ]
    module
  · show σ ((1 / 2 : ℂ) • (v - σ v)) = -((1 / 2 : ℂ) • (v - σ v))
    simp only [map_smul, map_sub, hσσ]
    module
  · show v = (1 / 2 : ℂ) • (v + σ v) + (1 / 2 : ℂ) • (v - σ v)
    module
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    dsimp only at ha hb hab
    subst hab
    refine Prod.ext ?_ ?_
    · show a = (1 / 2 : ℂ) • (a + b + σ (a + b))
      rw [map_add, ha, hb]
      module
    · show b = (1 / 2 : ℂ) • (a + b - σ (a + b))
      rw [map_add, ha, hb]
      module
