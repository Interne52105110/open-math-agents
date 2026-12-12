import OMAStatements.S_mo_491711
import Mathlib

/-!
Use functoriality of pushforward, the constant map, and the image of a point mass.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨fun _ U => ⟨id, U.map_id⟩, ?_, ?_, ?_⟩
  · rintro X Y Z U V W ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f ∘ g, (W.map_map g f).symm⟩
  · intro X Y x V
    refine ⟨fun _ => x, Ultrafilter.coe_injective ?_⟩
    rw [Ultrafilter.coe_map, Ultrafilter.coe_pure, Filter.map_const]
  · rintro X Y U y ⟨f, rfl⟩
    exact ⟨f y, Ultrafilter.map_pure f y⟩
