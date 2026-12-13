import OMAStatements.S_mo_257494
import Mathlib

/-!
The indicator depends only on the sign of x. Split the remaining integral
where its affine integrand changes sign. A negative point arbitrarily
close to zero then contradicts continuity.
-/

open OMA.S_mo_257494 in
theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hn (x : ℝ) (hx : x < 0) : F x = 0 := by
    have h (v : ℝ) : ¬ 0 ≤ v+x-v := by linarith
    unfold F
    simp only [h, ↓reduceIte, intervalIntegral.integral_zero]
  have hp (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 3/4) : F x = (3/4-x)^2/2 := by
    let a := 1/4 + x
    let f : ℝ → ℝ := fun v => max (v - a) 0
    have hc : Continuous f := (continuous_id.sub continuous_const).max continuous_const
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : a ≤ 1 := by dsimp [a]; linarith
    have he : F x = ∫ v in (0:ℝ)..1, f v := by
      apply intervalIntegral.integral_congr
      intro v _
      change (if 0 ≤ v+x-v then max (v-1/4-x) 0 else 0) = max (v-a) 0
      rw [if_pos (by linarith), sub_sub]
    have hl : (∫ v in (0:ℝ)..a, f v) = ∫ _ in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ha] at hv
      exact max_eq_right (sub_nonpos.mpr hv.2)
    have hr : (∫ v in a..1, f v) = ∫ v in a..1, v - a := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hb] at hv
      exact max_eq_left (sub_nonneg.mpr hv.1)
    have hi : Continuous (fun v : ℝ => v) := continuous_id
    have hj : Continuous (fun _ : ℝ => a) := continuous_const
    rw [he, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1), hl, hr,
      intervalIntegral.integral_sub (hi.intervalIntegrable a 1)
        (hj.intervalIntegrable a 1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    unfold a
    ring
  refine ⟨hn, hp, ?_⟩
  intro h
  obtain ⟨δ, hd, hc⟩ := Metric.continuousAt_iff.mp h (1/8) (by norm_num)
  have he := hc (show dist (-δ/2) (0:ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith)
  rw [hn _ (by linarith), hp 0 le_rfl (by norm_num), Real.dist_eq] at he
  norm_num at he
