import OMAStatements.S_mo_64615
import Mathlib

/-!
Precomposition with a continuous automorphism preserves products of
characters. Precomposition with its inverse undoes the operation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ a b f ha ha' hb hb' hf hf'
  let pre (g : K ≃* K) (h : Continuous g) (χ : ContinuousMonoidHom K Circle) :
      ContinuousMonoidHom K Circle :=
    χ.comp { g.toMonoidHom with continuous_toFun := h }
  let dual (g : K ≃* K) (h : Continuous g) (k : Continuous g.symm) :
      MulAut (ContinuousMonoidHom K Circle) :=
    { toFun := pre g h
      invFun := pre g.symm k
      left_inv := fun χ => ContinuousMonoidHom.ext fun x =>
        congrArg χ (g.apply_symm_apply x)
      right_inv := fun χ => ContinuousMonoidHom.ext fun x =>
        congrArg χ (g.symm_apply_apply x)
      map_mul' := fun _ _ => rfl }
  exact ⟨dual a ha ha', dual b hb hb', dual f hf hf', fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun h χ =>
      ContinuousMonoidHom.ext fun x => congrArg χ (h x)⟩
