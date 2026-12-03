import OMAStatements.S_mo_392503
import Mathlib

/-!
The norm of the second derivative equals the norm of the second iterated derivative, so the mean
value inequality on the segment gives ‖Df (x + t y) - Df x‖ ≤ M t ‖y‖. Then
g t = f (x + t y) - f x - t Df x y vanishes at 0 and has derivative of norm at most M ‖y‖^2 t,
which is the derivative of M ‖y‖^2 t^2 / 2; the fencing theorem gives the bound at t = 1.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_392503.main := by
  intro E F _ _ _ _ _ f x y M _ hC hB
  have key : ∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := fun p => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hseg : ∀ z ∈ segment ℝ x (x + y), ∃ t ∈ Icc (0 : ℝ) 1, z = x + t • y := by
    intro z hz
    rw [segment_eq_image', add_sub_cancel_left] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, rfl⟩
  have hdf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • y) := fun t ht =>
    ((hC t ht).of_le one_le_two).differentiableAt one_ne_zero
  have hdD : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ f) (x + t • y) := fun t ht =>
    ((hC t ht).fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  have hphi : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • y) - fderiv ℝ f x‖ ≤ M * t * ‖y‖ := by
    intro t ht
    have hmem : x + t • y ∈ segment ℝ x (x + y) := by
      rw [segment_eq_image', add_sub_cancel_left]
      exact ⟨t, ht, rfl⟩
    have h := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ f) (C := M)
      (fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hseg z hz
        exact hdD s hs)
      (fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hseg z hz
        rw [key]
        exact hB s hs)
      (left_mem_segment ℝ x (x + y)) hmem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
    rw [mul_assoc]
    exact h
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (x + s • y) - f x - s • fderiv ℝ f x y)
        (fderiv ℝ f (x + t • y) ((1 : ℝ) • y) - (1 : ℝ) • fderiv ℝ f x y) t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • y) ((1 : ℝ) • y) t :=
      ((hasDerivAt_id' (x := t)).smul_const y).const_add x
    have h1 : HasDerivAt (fun s : ℝ => f (x + s • y)) (fderiv ℝ f (x + t • y) ((1 : ℝ) • y)) t :=
      HasFDerivAt.comp_hasDerivAt (x := t) (hdf t ht).hasFDerivAt hl
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x y) ((1 : ℝ) • fderiv ℝ f x y) t :=
      (hasDerivAt_id' (x := t)).smul_const _
    exact (h1.sub_const (f x)).sub h2
  have hBd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M * ‖y‖ ^ 2 / 2 * (s * s))
      (M * ‖y‖ ^ 2 / 2 * (1 * t + t * 1)) t := fun t =>
    ((hasDerivAt_id' (x := t)).mul (hasDerivAt_id' (x := t))).const_mul _
  have hcont : ContinuousOn (fun s : ℝ => f (x + s • y) - f x - s • fderiv ℝ f x y) (Icc 0 1) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => f (x + s • y) - f x - s • fderiv ℝ f x y)
        (fderiv ℝ f (x + t • y) ((1 : ℝ) • y) - (1 : ℝ) • fderiv ℝ f x y) (Ici t) t :=
    fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have ha : ‖(fun s : ℝ => f (x + s • y) - f x - s • fderiv ℝ f x y) 0‖
      ≤ (fun s : ℝ => M * ‖y‖ ^ 2 / 2 * (s * s)) 0 := by
    simp
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • y) ((1 : ℝ) • y) - (1 : ℝ) • fderiv ℝ f x y‖
        ≤ M * ‖y‖ ^ 2 / 2 * (1 * t + t * 1) := by
    intro t ht
    rw [one_smul, one_smul]
    calc ‖fderiv ℝ f (x + t • y) y - fderiv ℝ f x y‖
        = ‖(fderiv ℝ f (x + t • y) - fderiv ℝ f x) y‖ := rfl
      _ ≤ ‖fderiv ℝ f (x + t • y) - fderiv ℝ f x‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * t * ‖y‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right (hphi t (Ico_subset_Icc_self ht)) (norm_nonneg y)
      _ = M * ‖y‖ ^ 2 / 2 * (1 * t + t * 1) := by ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hder ha hBd hbound
    (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, mul_one] at h1
  exact h1.trans_eq (by ring)
