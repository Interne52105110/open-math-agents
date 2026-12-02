import OMAStatements.S_mo_209974
import Mathlib

/-!
The first two parts are the geometric series. The third is analyticity of the inverse of a
nonvanishing analytic function. For the last, the binomial theorem gives that every row at
`s = 1/2` equals `((2/3) * (3/2)) ^ k = 1`, and a constant nonzero sequence is not summable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  have h23 : ‖(2 / 3 : ℂ)‖ < 1 := by norm_num
  refine ⟨fun s => ?_, fun z hz => hasSum_geometric_of_norm_lt_one hz, fun z hz => ?_,
    fun hs => ?_⟩
  · have h := hasSum_geometric_of_norm_lt_one h23
    have e : (1 - (2 / 3 : ℂ))⁻¹ = 3 := by norm_num
    rw [e] at h
    simp only [pow_zero, mul_one]
    exact h
  · refine AnalyticAt.fun_inv (AnalyticAt.fun_sub analyticAt_const analyticAt_id) ?_
    exact sub_ne_zero.mpr (Ne.symm hz)
  · have hrow : ∀ k : ℕ, OMA.S_mo_209974.row k (1 / 2 : ℂ) = 1 := by
      intro k
      have h : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2 : ℂ) ^ j
          = (1 / 2 + 1) ^ k := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
      unfold OMA.S_mo_209974.row
      rw [h, ← mul_pow]
      norm_num
    have h1 : Filter.Tendsto (fun k : ℕ => OMA.S_mo_209974.row k (1 / 2 : ℂ)) Filter.atTop
        (nhds 0) := hs.tendsto_atTop_zero
    simp only [hrow] at h1
    have h2 : (1 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
    exact one_ne_zero h2
