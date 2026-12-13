import OMAStatements.S_mo_310447
import Mathlib

/-!
Evaluation at one has inverse sending a fixed vector to its scalar multiples.
-/

open OMA.S_mo_310447 in
theorem OMA.solution : type_of% @OMA.S_mo_310447.main := by
  intro k G V _ _ _ _ _ _
  let F : equivHom k G V →ₗ[k] fixedSubmodule k G V :=
    { toFun := fun f => ⟨f.val 1, fun g => f.property g 1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (f : equivHom k G V) (c : k) : f.val c = c • (F f).val := by
    change f.val c = c • f.val 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have hb : Function.Bijective F := by
    constructor
    · intro f g h
      apply Subtype.ext
      apply LinearMap.ext
      intro c
      rw [he f, he g, h]
    · intro v
      let f : k →ₗ[k] V :=
        { toFun := fun c => c • v.val
          map_add' := fun a b => add_smul a b _
          map_smul' := fun a b => mul_smul a b _ }
      have hf : f ∈ equivHom k G V := by
        intro g c
        change g • (c • v.val) = c • v.val
        rw [smul_comm g c, v.property g]
      refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
      exact one_smul k v.val
  exact ⟨LinearEquiv.ofBijective F hb, fun _ => rfl⟩
