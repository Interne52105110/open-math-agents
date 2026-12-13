import OMAStatements.S_mo_233845
import Mathlib

/-!
Taking opposites identifies precomposition with left multiplication.
The given splitting induces a splitting through the finite free
module of tuples of opposite endomorphisms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233845.main := by
  intro A T _ _ _
  let R := (Module.End A T)ᵐᵒᵖ
  constructor
  · let _ : Module R (T →ₗ[A] T) := OMA.S_mo_233845.homModule A T T
    let e : (T →ₗ[A] T) ≃ₗ[R] R :=
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨⟨e⟩, Module.Projective.of_equiv' e.symm⟩
  · intro m X _ _ i p h
    let _ : Module R (T →ₗ[A] X) := OMA.S_mo_233845.homModule A T X
    let j : (T →ₗ[A] X) →ₗ[R] (Fin m → R) :=
      { toFun := fun f k => MulOpposite.op ((LinearMap.proj k).comp (i.comp f))
        map_add' := by
          intro f g
          funext k
          apply MulOpposite.unop_injective
          apply LinearMap.ext
          intro x
          change i (f x + g x) k = i (f x) k + i (g x) k
          rw [map_add, Pi.add_apply]
        map_smul' := fun _ _ => rfl }
    let q : (Fin m → R) →ₗ[R] (T →ₗ[A] X) :=
      { toFun := fun f => p.comp (LinearMap.pi fun k => MulOpposite.unop (f k))
        map_add' := by
          intro f g
          apply LinearMap.ext
          intro x
          exact map_add p (fun k => (MulOpposite.unop (f k)) x)
            (fun k => (MulOpposite.unop (g k)) x)
        map_smul' := fun _ _ => rfl }
    have hq (f : T →ₗ[A] X) : q (j f) = f := by
      apply LinearMap.ext
      intro x
      exact DFunLike.congr_fun h (f x)
    exact ⟨Module.Finite.of_surjective q (fun f => ⟨j f, hq f⟩),
      Module.Projective.of_split j q (LinearMap.ext hq)⟩
