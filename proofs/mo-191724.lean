import OMAStatements.S_mo_191724
import Mathlib

/-!
Apply the isometric Gelfand representation to the commutative closed star algebra. Its dense subalgebra still has dense image under the representation.
-/

open WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_191724.main := by
  intro H _ _ _ A h
  have hd : DenseRange (Set.inclusion A.le_topologicalClosure) :=
    (denseRange_inclusion_iff A.le_topologicalClosure).mpr Set.Subset.rfl
  have hc : IsClosed (A.topologicalClosure : Set (H →L[ℂ] H)) := A.isClosed_topologicalClosure
  let _ : CommRing A.topologicalClosure := A.commRingTopologicalClosure h
  let _ : CommCStarAlgebra A.topologicalClosure := {}
  let e := gelfandStarTransform A.topologicalClosure
  have hi : Isometry e := gelfandTransform_isometry _
  refine ⟨characterSpace ℂ A.topologicalClosure, inferInstance, inferInstance,
    inferInstance, e, hi, ?_⟩
  exact e.surjective.denseRange.comp hd hi.continuous
