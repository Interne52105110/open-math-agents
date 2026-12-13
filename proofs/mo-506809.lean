import OMAStatements.S_mo_506809
import Mathlib

/-!
Restrict the given map along the inclusion of subalgebras.
Each identity then holds by the corresponding identity in the larger algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_506809.main := by
  rintro R _ _ _ _ A B C hAB hBC ⟨E, h₁, h₂, h₃, h₄⟩
  let i : B →ₗ[ℂ] C :=
    { toFun := fun b => ⟨b.val, hBC b.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨E.comp i, h₁, fun a b t => h₂ a b (i t), fun t => h₃ (i t),
    fun t => h₄ (i t)⟩
