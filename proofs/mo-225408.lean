import OMAStatements.S_mo_225408
import Mathlib

/-!
If the range is dense and `f` factors through a closed subalgebra `S`, then the range lies in `S`, hence
so does its closure, which is everything. Conversely, `f` factors (by codomain restriction) through the
topological closure of its range, a closed subalgebra; it must be everything, so the range is dense.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · rintro hd S hS ⟨g, hg⟩
    have hsub : Set.range f ⊆ S := by
      rintro _ ⟨a, rfl⟩
      rw [← hg]
      exact (g a).2
    have hcl : closure (Set.range f) ⊆ S := hS.closure_subset_iff.2 hsub
    rw [hd.closure_range] at hcl
    exact eq_top_iff.2 (fun x _ => hcl (Set.mem_univ x))
  · intro H
    have hS := H ((f : A →ₐ[R] B).range.topologicalClosure)
      (Subalgebra.isClosed_topologicalClosure _)
      ⟨f.codRestrict _ (fun x => Subalgebra.le_topologicalClosure _ (AlgHom.mem_range_self _ x)),
        ContinuousAlgHom.ext fun _ => rfl⟩
    intro x
    have hx : x ∈ (f : A →ₐ[R] B).range.topologicalClosure := hS ▸ Algebra.mem_top
    have hx' : x ∈ closure (((f : A →ₐ[R] B).range : Set B)) := hx
    refine closure_mono (fun y hy => ?_) hx'
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hy
    exact ⟨a, rfl⟩
