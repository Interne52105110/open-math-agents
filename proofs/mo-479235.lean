import OMAStatements.S_mo_479235
import Mathlib

/-!
Use eventual upper estimates for each distance sequence. The triangle inequality passes these to nearby centers and convex combinations.
-/

open Filter OMA.S_mo_479235 in
theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f hb
  obtain ⟨R,hR⟩ := hb
  have iff' (x : E) (r : ℝ) : asympRadius f x ≤ r ↔
      ∀ y > r, ∀ᶠ i in atTop, ‖f i - x‖ ≤ y :=
    limsup_le_iff' (isCoboundedUnder_le_of_le _ (fun i => norm_nonneg (f i - x)))
      (isBoundedUnder_of ⟨R + ‖x‖, fun i => (norm_sub_le _ _).trans (add_le_add (hR i) le_rfl)⟩)
  have est (x : E) := (iff' x _).mp le_rfl
  have lip (x y : E) : asympRadius f x ≤ asympRadius f y + ‖x - y‖ := by
    apply (iff' x _).mpr
    intro z hz
    filter_upwards [est y (z - ‖x-y‖) (by linarith)] with i hi
    have h := norm_sub_le (f i - y) (x - y)
    rw [show f i - y - (x - y) = f i - x by abel] at h
    linarith
  constructor
  · intro x y
    have h := lip y x
    rw [norm_sub_rev y x] at h
    exact abs_le.mpr ⟨by linarith, by linarith [lip x y]⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    apply (iff' _ _).mpr
    intro z hz
    let d := z - (a * asympRadius f x + b * asympRadius f y)
    have hd : 0 < d := sub_pos.mpr hz
    filter_upwards [est x (_ + d) (lt_add_of_pos_right _ hd),
      est y (_ + d) (lt_add_of_pos_right _ hd)] with i hx hy
    have he : f i - (a • x + b • y) = a • (f i - x) + b • (f i - y) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [he]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hd' : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
    have he' : z = d + (a * asympRadius f x + b * asympRadius f y) := by unfold d; ring
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
