import OMAStatements.S_mo_446988
import Mathlib

/-!
Translations carry components to components. Membership in the zero component is preserved by translating both points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have tr (x : G) : (fun y => P + y) '' connectedComponent x =
      connectedComponent (P + x) := vadd_connectedComponent P x
  have hz : (fun y => P + y) '' connectedComponent 0 = connectedComponent P := by
    rw [tr, add_zero]
  have e : (fun y => P + y) '' connectedComponent 0 = connectedComponent 0 ↔
      P ∈ connectedComponent 0 := by
    rw [hz]
    exact ⟨fun h => by rw [← h]; exact mem_connectedComponent,
      fun h => (connectedComponent_eq h).symm⟩
  refine ⟨hz, e, fun h => e.mp (h 0), ?_⟩
  intro h x
  rw [tr]
  apply Eq.symm
  apply connectedComponent_eq
  have hx := (continuous_id.add (continuous_const (y := x))).image_connectedComponent_subset 0
  simpa using hx (Set.mem_image_of_mem _ h)
