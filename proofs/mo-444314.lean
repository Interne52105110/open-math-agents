import OMAStatements.S_mo_444314
import Mathlib

/-!
Scale the closed disk into the unit ball and bound the image distance by its radius.
The left summand is closed, so it contains every pointwise limit.
-/

open OMA.S_mo_444314 in
open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_444314.main := by
  intro X inst E R neck u z C lip hc hd
  have disk : ∀ r : ℝ, ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧ r < Metric.infDist (u i (z i)) (E i) ∧
      Set.MapsTo (rescale (u i) (z i) (C i)) (Metric.closedBall 0 r) (E i)ᶜ := by
    intro r
    filter_upwards [hc.eventually (eventually_gt_atTop r),
      hd.eventually (eventually_gt_atTop r), hc.eventually (eventually_gt_atTop 0)]
      with i hi di ci
    refine ⟨hi, di, ?_⟩
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    let y := z i + w / ((C i : ℝ) : ℂ)
    have hy : dist y (z i) = ‖w‖ / (C i : ℝ) := by
      simp [y, dist_eq_norm]
    have hb : y ∈ Metric.closedBall (z i) 1 := by
      rw [Metric.mem_closedBall, hy, div_le_iff₀ ci, one_mul]
      exact hw.trans hi.le
    have hl := (lip i).dist_le_mul y hb (z i) (Metric.mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1))
    rw [hy, mul_div_cancel₀ _ ci.ne'] at hl
    intro he
    exact di.not_ge ((Metric.infDist_le_dist_of_mem he).trans
      ((dist_comm _ _).le.trans (hl.trans hw)))
  refine ⟨disk, ?_⟩
  intro a b ht
  rintro _ ⟨w, rfl⟩
  apply isClosed_range_inl.mem_of_tendsto (ht w)
  filter_upwards [disk ‖w‖] with i hi
  have he := hi.2.2 (show w ∈ Metric.closedBall 0 ‖w‖ by simp)
  unfold splitView
  rw [dif_pos he]
  exact ⟨_, rfl⟩
