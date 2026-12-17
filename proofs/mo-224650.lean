import OMAStatements.S_mo_224650
import Mathlib

/-!
Equip the set of metrics with the discrete topology. Each singleton is a chart
onto the entire zero-dimensional Banach space.
-/

open scoped ContDiff in
open OMA.S_mo_224650 in
theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H _ I M _ _ _ _ _
  generalize Bundle.ContMDiffRiemannianMetric I (k : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
    (TangentSpace I (M := M)) = X
  classical
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let E := Fin 0 → ℝ
  refine ⟨⊥, E, inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance, ?_⟩
  let chart (x : X) : OpenPartialHomeomorph X E :=
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => rfl
      left_inv' := fun _ h => (Set.mem_singleton_iff.mp h).symm
      right_inv' := fun _ _ => Subsingleton.elim _ _
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const }
  exact ⟨{ atlas := Set.range chart
           chartAt := chart
           mem_chart_source := fun _ => rfl
           chart_mem_atlas := fun x => Set.mem_range_self x }⟩

