import OMAStatements.S_mo_247882
import Mathlib

/-!
Each coordinate difference lies in [-1, 1], so its square is at most 1; the diagonal gives 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨?_, by norm_num⟩
  intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
  nlinarith [mul_nonneg hx0 hu0, mul_nonneg hy0 hv0, mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hu1),
    mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hv1), mul_nonneg hx0 (sub_nonneg.2 hx1),
    mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg hy0 (sub_nonneg.2 hy1), mul_nonneg hv0 (sub_nonneg.2 hv1)]
