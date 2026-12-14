import OMAStatements.S_mo_256551
import Mathlib

/-!
Subtract the lifting, then differentiate the reflected functions by the chain rule.
At the boundary the time derivatives vanish, so compatibility forces the second
space derivative to vanish too. Glue the two one-sided derivatives there.
-/

open OMA.S_mo_256551 in
theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro c σ st stt sz szz τ ut utt uz uzz f hc hst hstt hsz hszz hut hutt huz huzz eqn si ui bd w wt wtt wz wzz g
  have dt (t z : ℝ) (hz : 0 ≤ z) : HasDerivAt (fun s => w s z) (wt t z) t :=
    (hst t z hz).sub (hut t z hz)
  have dtt (t z : ℝ) (hz : 0 ≤ z) : HasDerivAt (fun s => wt s z) (wtt t z) t :=
    (hstt t z hz).sub (hutt t z hz)
  have dz (t z : ℝ) (hz : 0 ≤ z) : HasDerivAt (w t) (wz t z) z :=
    (hsz t z hz).sub (huz t z hz)
  have dzz (t z : ℝ) (hz : 0 ≤ z) : HasDerivAt (wz t) (wzz t z) z :=
    (hszz t z hz).sub (huzz t z hz)
  have eq (t z : ℝ) (hz : 0 ≤ z) : wtt t z = c ^ 2 * wzz t z + g t z := by
    dsimp [wtt, wzz, g]
    rw [eqn t z hz]
    ring
  have wb (t : ℝ) : w t 0 = 0 := sub_eq_zero.mpr ((bd t).1.trans (bd t).2.symm)
  have wtb (t : ℝ) : wt t 0 = 0 := by
    have h := dt t 0 le_rfl
    simp only [wb] at h
    exact h.unique (hasDerivAt_const t (0 : ℝ))
  have wttb (t : ℝ) : wtt t 0 = 0 := by
    have h := dtt t 0 le_rfl
    simp only [wtb] at h
    exact h.unique (hasDerivAt_const t (0 : ℝ))
  have reflect (u : ℝ → ℝ) (d x : ℝ) (h : HasDerivAt u d (-x)) :
      HasDerivAt (fun y => u (-y)) (-d) x := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      h.comp x (hasDerivAt_id' x).neg
  have glue (u v : ℝ → ℝ) (d : ℝ) (hu : HasDerivAt u d 0)
      (hv : HasDerivAt v d 0) (e : u 0 = v 0) :
      HasDerivAt (fun y => if 0 ≤ y then u y else v y) d 0 := by
    rw [← hasDerivWithinAt_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · exact hv.hasDerivWithinAt.congr (fun _ hy => if_neg (not_le.mpr hy))
        (by rw [if_pos le_rfl, e])
    · exact hu.hasDerivWithinAt.congr (fun _ hy => if_pos hy) (if_pos le_rfl)
  refine ⟨fun _ _ hz => if_pos hz, fun t => by simp [oddExt, wb], ?_, ?_, ?_⟩
  · have ini (z : ℝ) (hz : 0 ≤ z) : w 0 z = 0 ∧ HasDerivAt (fun s => w s z) 0 0 := by
      have e : wt 0 z = 0 := by simp [wt, (si z hz).2, (ui z hz).2]
      exact ⟨by simp [w, (si z hz).1, (ui z hz).1], by simpa only [e] using dt 0 z hz⟩
    intro z
    by_cases hz : 0 ≤ z
    · simpa only [oddExt, if_pos hz] using ini z hz
    · obtain ⟨he, hd⟩ := ini (-z) (by linarith)
      simp only [oddExt, if_neg hz, he, neg_zero, true_and]
      have hneg := hd.neg
      rw [neg_zero] at hneg
      exact hneg
  · intro t z hz
    rcases lt_or_gt_of_ne hz with hn | hp
    · have h : 0 ≤ -z := by linarith
      have r := (reflect _ _ z (dz t (-z) h)).neg
      rw [neg_neg] at r
      simp only [oddExt, evenExt, if_neg (not_le.mpr hn)]
      refine ⟨(dt t (-z) h).neg, (dtt t (-z) h).neg, ?_, ?_, ?_⟩
      · apply r.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hn] with y hy using if_neg (not_le.mpr hy)
      · apply (reflect _ _ z (dzz t (-z) h)).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hn] with y hy using if_neg (not_le.mpr hy)
      · rw [eq t (-z) h]
        ring
    · simp only [oddExt, evenExt, if_pos hp.le]
      refine ⟨dt t z hp.le, dtt t z hp.le, ?_, ?_, eq t z hp.le⟩
      · apply (dz t z hp.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hp] with y hy using if_pos hy.le
      · apply (dzz t z hp.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hp] with y hy using if_pos hy.le
  · intro t hg
    have ez := eq t 0 le_rfl
    rw [wttb, hg, add_zero] at ez
    have he := (mul_eq_zero.mp ez.symm).resolve_left (pow_ne_zero 2 hc)
    simp only [evenExt, oddExt, if_pos le_rfl]
    refine ⟨?_, ?_, by rw [wttb, hg, mul_zero, add_zero]⟩
    · apply glue (w t) (fun y => -w t (-y)) _ (dz t 0 le_rfl)
      · have hneg := (reflect (w t) (wz t 0) 0 (by rw [neg_zero]; exact dz t 0 le_rfl)).neg
        rw [neg_neg] at hneg
        exact hneg
      · simp [wb]
    · have h := dzz t 0 le_rfl
      rw [he] at h
      apply glue (wz t) (fun y => wz t (-y)) _ h
      · simpa only [neg_zero] using reflect (wz t) 0 0 (by rw [neg_zero]; exact h)
      · rw [neg_zero]
