import OMAStatements.S_mo_363566
import Mathlib

/-!
Pointed cones are convex, so both convex hulls are the cones themselves. The dual of a set equals
the dual of its closure (the half-spaces defining the dual are closed). Then both directions follow
from the double dual theorem for proper cones, applied to the closure of B (forward) and to A
itself, which is closed (backward).
-/

theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro E _ _ _ A B
  have hA : convexHull ℝ (A : Set E) = A := A.convex.convexHull_eq
  have hB : convexHull ℝ (B : Set E) = B := B.convex.convexHull_eq
  rw [hA, hB]
  have h1 : ProperCone.dual (innerₗ E).flip (closure (B : Set E)) =
      ProperCone.dual (innerₗ E).flip (B : Set E) := by
    apply le_antisymm (ProperCone.dual_le_dual subset_closure)
    intro y hy
    rw [ProperCone.mem_dual] at hy ⊢
    intro x hx
    have hc : IsClosed {z : E | 0 ≤ (innerₗ E).flip z y} :=
      isClosed_le continuous_const ((innerₗ E).flip.flip y).continuous_of_finiteDimensional
    exact closure_minimal (fun z hz => hy hz) hc hx
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]
      exact (ProperCone.dual _ _).isClosed
    · let Bc : ProperCone ℝ E := Submodule.closure B
      calc closure (B : Set E) = (Bc : Set E) := rfl
        _ = (ProperCone.dual (innerₗ E) (ProperCone.dual (innerₗ E).flip (Bc : Set E) : Set E) :
              Set E) := by rw [ProperCone.dual_dual_flip]
        _ = (ProperCone.dual (innerₗ E)
              (ProperCone.dual (innerₗ E).flip (closure (B : Set E)) : Set E) : Set E) := rfl
        _ = (ProperCone.dual (innerₗ E)
              (ProperCone.dual (innerₗ E).flip (B : Set E) : Set E) : Set E) := by rw [h1]
        _ = (ProperCone.dual (innerₗ E) (A : Set E) : Set E) := by rw [h]
  · rintro ⟨hAc, h2⟩
    let Ac : ProperCone ℝ E := { toSubmodule := A, isClosed' := hAc }
    calc (A : Set E) = (Ac : Set E) := rfl
      _ = (ProperCone.dual (innerₗ E).flip (ProperCone.dual (innerₗ E) (Ac : Set E) : Set E) :
            Set E) := by rw [ProperCone.dual_flip_dual]
      _ = (ProperCone.dual (innerₗ E).flip
            (ProperCone.dual (innerₗ E) (A : Set E) : Set E) : Set E) := rfl
      _ = (ProperCone.dual (innerₗ E).flip (closure (B : Set E)) : Set E) := by rw [h2]
      _ = (ProperCone.dual (innerₗ E).flip (B : Set E) : Set E) := by rw [h1]
