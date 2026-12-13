import OMAStatements.S_mo_119341
import Mathlib

/-!
Vanishing of the coboundary is precisely Leibniz's rule. Then apply the universal property.
-/

open OMA.S_mo_119341 in
theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
  have h (f : R →ₗ[k] M) : f ∈ LinearMap.ker (hochschildD1 k R M) ↔
      ∀ a b, f (a * b) = a • f b + b • f a := by
    rw [LinearMap.mem_ker]
    constructor
    · intro he a b
      have hh := DFunLike.congr_fun (DFunLike.congr_fun he a) b
      change f (a * b) - a • f b - b • f a = 0 at hh
      rw [sub_sub, sub_eq_zero] at hh
      exact hh
    · intro he
      ext a b
      change f (a * b) - a • f b - b • f a = 0
      rw [sub_sub, sub_eq_zero, he]
  exact
    { toFun := fun f => Derivation.mk' f.val ((h _).mp f.property)
      invFun := fun D => ⟨D.toLinearMap, (h _).mpr D.leibniz⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
