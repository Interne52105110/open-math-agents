import OMAStatements.S_mo_498665
import Mathlib

/-!
The direct sum map of a cyclic family kills the boundary generators.
Descend it to the quotient and check uniqueness on each summand.
-/

open OMA.S_mo_498665 in
theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  constructor
  · intro x y f g
    apply (Submodule.Quotient.eq (barBoundary C)).mpr
    exact Submodule.subset_span ⟨x, y, f, g, rfl⟩
  intro M _ _ τ h
  let F : BarZero C →ₗ[k] M := DirectSum.toModule k C.Obj M τ
  have H (x : C.Obj) (a : C.Hom x x) : F (barZeroIncl C x a) = τ x a :=
    by unfold F barZeroIncl; rw [DirectSum.toModule_lof]
  have hf : barBoundary C ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, f, g, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, H, H, h x y f g, sub_self]
  refine ⟨(barBoundary C).liftQ F hf, fun x => LinearMap.ext (H x), ?_⟩
  intro ψ hψ
  have he : ψ.comp (barBoundary C).mkQ = F := by
    apply DirectSum.linearMap_ext
    intro x
    exact (hψ x).trans (LinearMap.ext (H x)).symm
  apply LinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := (barBoundary C).mkQ_surjective q
  exact LinearMap.congr_fun he a
