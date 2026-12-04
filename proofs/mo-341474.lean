import OMAStatements.S_mo_341474
import Mathlib

/-!
Vector computation. With a = A - C, b = B - C, the right angle gives inner a b = 0, and every
difference of A, B, C, M = midpoint is s a + t b, so each inner product is s u ‖a‖² + t v ‖b‖².
The sign of the inner product at each vertex gives the acute or obtuse angle, and the squared
distances from M to A, B, C all equal (‖a‖² + ‖b‖²) / 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341474.main := by
  intro A B C hAC hBC hang
  have acute : ∀ P Q R : EuclideanSpace ℝ (Fin 2), 0 < inner ℝ (P - Q) (R - Q) →
      EuclideanGeometry.angle P Q R < Real.pi / 2 := by
    intro P Q R h
    have h1 : P - Q ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_left] at h
      exact lt_irrefl _ h
    have h2 : R - Q ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_right] at h
      exact lt_irrefl _ h
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
      Real.arccos_lt_pi_div_two]
    exact div_pos h (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2))
  have obtuse : ∀ P Q R : EuclideanSpace ℝ (Fin 2), inner ℝ (P - Q) (R - Q) < 0 →
      Real.pi / 2 < EuclideanGeometry.angle P Q R := by
    intro P Q R h
    have h1 : P - Q ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_left] at h
      exact lt_irrefl _ h
    have h2 : R - Q ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_right] at h
      exact lt_irrefl _ h
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle]
    refine lt_of_not_ge (fun h' => ?_)
    rw [Real.arccos_le_pi_div_two] at h'
    have := div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2))
    linarith
  set a : EuclideanSpace ℝ (Fin 2) := A - C with ha_def
  set b : EuclideanSpace ℝ (Fin 2) := B - C with hb_def
  have hab : inner ℝ a b = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hang
    exact hang
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
  have ha2 : 0 < ‖a‖ ^ 2 := by positivity
  have hb2 : 0 < ‖b‖ ^ 2 := by positivity
  have key : ∀ s t u v : ℝ, inner ℝ (s • a + t • b) (u • a + v • b) =
      s * u * ‖a‖ ^ 2 + t * v * ‖b‖ ^ 2 := by
    intro s t u v
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hab, hba]
    ring
  set M := midpoint ℝ A B with hM_def
  have hM : M = (2 : ℝ)⁻¹ • (A + B) := by
    rw [hM_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hMA : M - A = (-(1 / 2) : ℝ) • a + (1 / 2 : ℝ) • b := by rw [hM, ha_def, hb_def]; module
  have hCA : C - A = (-1 : ℝ) • a + (0 : ℝ) • b := by rw [ha_def, hb_def]; module
  have hAM : A - M = (1 / 2 : ℝ) • a + (-(1 / 2) : ℝ) • b := by rw [hM, ha_def, hb_def]; module
  have hCM : C - M = (-(1 / 2) : ℝ) • a + (-(1 / 2) : ℝ) • b := by
    rw [hM, ha_def, hb_def]; module
  have hAC' : A - C = (1 : ℝ) • a + (0 : ℝ) • b := by rw [ha_def, hb_def]; module
  have hMC : M - C = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by rw [hM, ha_def, hb_def]; module
  have hBM : B - M = (-(1 / 2) : ℝ) • a + (1 / 2 : ℝ) • b := by rw [hM, ha_def, hb_def]; module
  have hCB : C - B = (0 : ℝ) • a + (-1 : ℝ) • b := by rw [ha_def, hb_def]; module
  have hBC' : B - C = (0 : ℝ) • a + (1 : ℝ) • b := by rw [ha_def, hb_def]; module
  have hMB : M - B = (1 / 2 : ℝ) • a + (-(1 / 2) : ℝ) • b := by rw [hM, ha_def, hb_def]; module
  have nsq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = inner ℝ x x := fun x =>
    (real_inner_self_eq_norm_sq x).symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nsq, nsq,
      hMA, hMC, key, key]
    ring
  · rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nsq, nsq,
      hMB, hMC, key, key]
    ring
  · intro hne
    have hne' : ‖a‖ ≠ ‖b‖ := by
      rw [dist_comm C A, dist_comm C B, dist_eq_norm, dist_eq_norm] at hne
      exact hne
    have hMAC : 0 < inner ℝ (M - A) (C - A) := by rw [hMA, hCA, key]; linarith
    have hACM : 0 < inner ℝ (A - C) (M - C) := by rw [hAC', hMC, key]; linarith
    have hMBC : 0 < inner ℝ (M - B) (C - B) := by rw [hMB, hCB, key]; linarith
    have hBCM : 0 < inner ℝ (B - C) (M - C) := by rw [hBC', hMC, key]; linarith
    have hAMC : inner ℝ (A - M) (C - M) = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 4 := by
      rw [hAM, hCM, key]; ring
    have hBMC : inner ℝ (B - M) (C - M) = (‖a‖ ^ 2 - ‖b‖ ^ 2) / 4 := by
      rw [hBM, hCM, key]; ring
    unfold OMA.S_mo_341474.IsAcute OMA.S_mo_341474.IsObtuse
    rcases lt_or_gt_of_ne hne' with h | h
    · have h2 : ‖a‖ ^ 2 < ‖b‖ ^ 2 := by nlinarith
      left
      refine ⟨⟨acute _ _ _ hMAC, acute _ _ _ (by rw [hAMC]; linarith), acute _ _ _ hACM⟩, ?_⟩
      exact Or.inr (Or.inl (obtuse _ _ _ (by rw [hBMC]; linarith)))
    · have h2 : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by nlinarith
      right
      refine ⟨Or.inr (Or.inl (obtuse _ _ _ (by rw [hAMC]; linarith))), ?_⟩
      exact ⟨acute _ _ _ hMBC, acute _ _ _ (by rw [hBMC]; linarith), acute _ _ _ hBCM⟩
