import OMAStatements.S_mo_234932
import Mathlib

/-!
Let `w = ∑ c i • v i`. By linearity `T w = ∑ c i • T (v i)`. The second bound is the operator
norm bound for `T` at `w`; the first is the operator norm bound for `T.symm` at `T w`,
since `w = T.symm (T w)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have hT : T (∑ i ∈ S, c i • v i) = ∑ i ∈ S, c i • T (v i) := by
    simp only [map_sum, map_smul]
  constructor
  · calc ‖∑ i ∈ S, c i • v i‖ = ‖(T.symm : E →L[ℝ] E) (T (∑ i ∈ S, c i • v i))‖ := by
          rw [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply]
      _ ≤ ‖(T.symm : E →L[ℝ] E)‖ * ‖T (∑ i ∈ S, c i • v i)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(T.symm : E →L[ℝ] E)‖ * ‖∑ i ∈ S, c i • T (v i)‖ := by rw [hT]
  · calc ‖∑ i ∈ S, c i • T (v i)‖ = ‖(T : E →L[ℝ] E) (∑ i ∈ S, c i • v i)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, hT]
      _ ≤ ‖(T : E →L[ℝ] E)‖ * ‖∑ i ∈ S, c i • v i‖ := ContinuousLinearMap.le_opNorm _ _
