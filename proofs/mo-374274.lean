import OMAStatements.S_mo_374274
import Mathlib

/-!
Restrict to the supporting interval for the size estimate. Compact support
passes to the derivative, so the whole-line fundamental theorem applies.
Finally place a positive bump to the right of the compact set.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_374274.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M hr _ φ _ hs hb
    have hz (x : ℝ) (hx : x ∉ Icc (-R) R) : φ x = 0 :=
      hs x (lt_of_not_ge (fun h => hx (abs_le.mp h)))
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := φ)
      (s := Icc (-R) R) (C := M) isCompact_Icc.measure_lt_top
      (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, Real.norm_eq_abs,
      Real.volume_real_Icc_of_le (by linarith : -R ≤ R)] at hh
    exact hh.trans_eq (by ring)
  · intro R _ f hf hd hz
    have h : HasCompactSupport f := by
      apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (s := Icc (-R) R)
      apply closure_minimal _ isClosed_Icc
      intro x hx
      exact abs_le.mp (le_of_not_ge fun h => hx (hz x h))
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hf x).hasDerivAt)
      (hd.integrable_of_hasCompactSupport h.deriv)
      (hf.continuous.integrable_of_hasCompactSupport h)
  · intro K hK
    obtain ⟨a, ha⟩ := hK.bddAbove
    let b : ContDiffBump (a + 2) := ⟨1, 2, by norm_num, by norm_num⟩
    refine ⟨b, b.continuous, ⟨|a + 2| + 2, ?_⟩, ?_, ?_⟩
    · intro x hx
      apply b.zero_of_le_dist
      change 2 ≤ dist x (a + 2)
      rw [Real.dist_eq]
      linarith [abs_sub_abs_le_abs_sub x (a + 2)]
    · intro x hx
      apply b.zero_of_le_dist
      change 2 ≤ dist x (a + 2)
      rw [Real.dist_eq]
      linarith [ha hx, neg_le_abs (x - (a + 2))]
    · exact (b.integral_pos (μ := volume)).ne'
