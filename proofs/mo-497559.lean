import OMAStatements.S_mo_497559
import Mathlib

/-!
Where `sin (t / 2) ≠ 0` the kernel is at most `(1 / k) / sin (t / 2) ^ 2`, which tends to `0`.
Where `sin (t / 2) = 0` it equals `k`, which tends to infinity; so at `t = 0` there is no finite
limit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have h2 : ∀ t, Real.sin (t / 2) = 0 →
      Filter.Tendsto (fun k => OMA.S_mo_497559.fejer k t) Filter.atTop Filter.atTop := by
    intro t ht
    have e : (fun k => OMA.S_mo_497559.fejer k t) = fun k : ℕ => (k : ℝ) := by
      funext k
      unfold OMA.S_mo_497559.fejer
      rw [if_pos ht]
    rw [e]
    exact tendsto_natCast_atTop_atTop
  refine ⟨?_, h2, ?_⟩
  · intro t ht
    have e : (fun k => OMA.S_mo_497559.fejer k t) = fun k : ℕ =>
        (1 / (k : ℝ)) * (Real.sin ((k : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2 := by
      funext k
      unfold OMA.S_mo_497559.fejer
      rw [if_neg ht]
    rw [e]
    have hlim : Filter.Tendsto (fun k : ℕ => (1 / (k : ℝ)) * (1 / Real.sin (t / 2)) ^ 2)
        Filter.atTop (nhds 0) := by
      have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        ((1 / Real.sin (t / 2)) ^ 2)
      rwa [zero_mul] at h0
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hlim
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_pow, div_pow, one_pow]
    gcongr
    exact Real.sin_sq_le_one _
  · rintro ⟨F, hF⟩
    exact not_tendsto_atTop_of_tendsto_nhds (hF 0) (h2 0 (by simp))
