import OMAStatements.S_mo_212518
import Mathlib

/-!
No recurrence is needed. If the quotient tended to `1` along the product filter, it would be
larger than `1 / 2` on a product of two sets that are eventually everything. Take `x` in the first
set and then `y` in the second set with `y` larger than the degree of `P x`: the coefficient of
index `y` vanishes, so the quotient is `0`, which is not larger than `1 / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  rintro P - - - ⟨f, hf⟩
  have h := hf.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨x, hx⟩ := ha.exists
  obtain ⟨y, hy, hxy⟩ := (hb.and (Filter.eventually_gt_atTop (P x).natDegree)).exists
  have h2 : (1 / 2 : ℝ) < (P x).coeff y / f (x, y) := hab hx hy
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hxy, zero_div] at h2
  norm_num at h2
