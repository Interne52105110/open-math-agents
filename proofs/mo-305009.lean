import OMAStatements.S_mo_305009
import Mathlib

/-!
The center is closed by continuity of multiplication and contains the unit.
The pure filter at the unit therefore works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  refine ⟨NonUnitalStarSubalgebra.center ℂ A, ?_, ?_, ?_⟩
  · have he : (NonUnitalStarSubalgebra.center ℂ A : Set A) =
        ⋂ b : A, {a : A | b * a = a * b} := by
      ext a
      rw [Set.mem_iInter]
      exact NonUnitalStarSubalgebra.mem_center_iff
    rw [he]
    exact isClosed_iInter fun b => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  · intro x _ y hy
    exact NonUnitalStarSubalgebra.mem_center_iff.mp hy x
  · refine ⟨pure 1, Filter.IsApproximateUnit.pure_one A, ?_⟩
    change (1 : A) ∈ NonUnitalStarSubalgebra.center ℂ A
    exact NonUnitalStarSubalgebra.mem_center_iff.mpr fun b => by simp
