import OMAStatements.S_mo_365481
import Mathlib

/-!
The closed linear span of the forward orbit of a nonzero vector is
invariant and separable, hence proper.
-/

open TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_365481.main := by
  intro E _ _ h T
  have : Nontrivial E := by
    by_contra! hE
    exact h (by infer_instance)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let s := Set.range (fun n : ℕ => T^[n] x)
  let V := Submodule.span ℂ s
  have hv : V.map T.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span (R := ℂ) (s := s)
      ⟨n + 1, Function.iterate_succ_apply' T n x⟩
  refine ⟨V.topologicalClosure, V.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro he
    have hm : x ∈ V.topologicalClosure :=
      V.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
    rw [he] at hm
    exact hx hm
  · intro he
    have hs : IsSeparable (V.topologicalClosure : Set E) :=
      ((Set.countable_range (fun n : ℕ => T^[n] x)).isSeparable.span (R := ℂ)).closure
    rw [he, Submodule.top_coe] at hs
    exact h (isSeparable_univ_iff.mp hs)
  · intro y hy
    exact (V.topologicalClosure_map T).trans (Submodule.topologicalClosure_mono hv)
      (show T y ∈ V.topologicalClosure.map T.toLinearMap from ⟨y, hy, rfl⟩)
