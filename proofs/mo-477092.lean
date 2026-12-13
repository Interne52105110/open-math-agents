import OMAStatements.S_mo_477092
import Mathlib

/-!
Define brackets by evaluation, checking each identity pointwise.
The tensor bracket is the scalar extension construction.
-/

open OMA.S_mo_477092 in
theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L _ _ _
  constructor
  · intro X
    let lr : LieRing (X → L) :=
      { bracket := fun f g x => ⁅f x, g x⁆
        add_lie := fun _ _ _ => funext fun _ => add_lie _ _ _
        lie_add := fun _ _ _ => funext fun _ => lie_add _ _ _
        lie_self := fun _ => funext fun _ => lie_self _
        leibniz_lie := fun _ _ _ => funext fun _ => leibniz_lie _ _ _ }
    let la : LieAlgebra k (X → L) :=
      { lie_smul := fun t f g => funext fun x => lie_smul t (f x) (g x) }
    refine ⟨lr, la, fun _ _ _ => rfl, ?_⟩
    intro M _ _ _ _
    let lm : LieRingModule (X → L) (X → M) :=
      { bracket := fun f m x => ⁅f x, m x⁆
        add_lie := fun _ _ _ => funext fun _ => add_lie _ _ _
        lie_add := fun _ _ _ => funext fun _ => lie_add _ _ _
        leibniz_lie := fun _ _ _ => funext fun _ => leibniz_lie _ _ _ }
    exact ⟨lm, { smul_lie := fun t f m => funext fun x => smul_lie t (f x) (m x)
                 lie_smul := fun t f m => funext fun x => lie_smul t (f x) (m x) },
      fun _ _ _ => rfl⟩
  · intro A _ _
    exact ⟨inferInstance, inferInstance, fun _ _ _ _ => rfl⟩
