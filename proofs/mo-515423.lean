import OMAStatements.S_mo_515423
import Mathlib

/-!
Evaluate on a countable dense sequence. Continuity extends equality to the whole space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_515423.main := by
  intro X _ _ _
  let φ : C(X, ℂ) →⋆ₐ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f n => f (TopologicalSpace.denseSeq X n)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  refine ⟨φ, ?_⟩
  intro f g h
  exact DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq X).equalizer
    f.continuous g.continuous h)
