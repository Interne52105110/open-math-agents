import OMAStatements.S_mo_255272
import Mathlib

/-!
Move the operator across the inner product. A difference in the kernel and its orthogonal complement vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q h
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    change _ ↔ Q x = 0
    constructor
    · intro hx
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [← h]
      exact hx _ ⟨Q x, rfl⟩
    · rintro hx _ ⟨y, rfl⟩
      change inner ℝ (Q y) x = 0
      rw [h, hx, inner_zero_right]
  · intro x _ y hy
    change Q y = 0 at hy
    change inner ℝ y (Q x) = 0
    rw [← h, hy, inner_zero_left]
  · intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : x.val - y.val ∈ LinearMap.ker Q.toLinearMap := by
      change Q (x.val - y.val) = 0
      exact (map_sub Q _ _).trans (sub_eq_zero.mpr he)
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      (Submodule.inner_right_of_mem_orthogonal hk (Submodule.sub_mem _ x.property y.property))
