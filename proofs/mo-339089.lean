import OMAStatements.S_mo_339089
import Mathlib

/-!
The quotient norm detects equality. The bound forces equal images for inseparable representatives, so lift the map and verify its laws on representatives.
-/

open SeparationQuotient in
theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  have eq : ∀ x y : E, mk x = mk y ↔ ‖x - y‖ = 0 := by
    intro x y
    rw [← sub_eq_zero, ← norm_eq_zero]
    rfl
  refine ⟨fun _ => rfl, fun _ => norm_eq_zero, eq,
    isClosed_eq continuous_norm continuous_const, ?_⟩
  intro F _ _ f C _ hf
  have he : ∀ x y, Inseparable x y → f x = f y := by
    intro x y h
    have hb := hf (x - y)
    rw [(eq x y).mp (mk_eq_mk.mpr h), mul_zero, map_sub] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  let g : SeparationQuotient E →ₗ[ℝ] F :=
    { toFun := lift f he
      map_add' := by
        intro a b
        obtain ⟨x, rfl⟩ := surjective_mk a
        obtain ⟨y, rfl⟩ := surjective_mk b
        exact map_add f x y
      map_smul' := by
        intro r a
        obtain ⟨x, rfl⟩ := surjective_mk a
        exact map_smul f r x }
  refine ⟨g, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := surjective_mk a
    exact hf x
  · intro b hb
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := surjective_mk a
    exact hb.1 x
