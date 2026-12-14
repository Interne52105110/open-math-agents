import OMAStatements.S_mo_283383
import Mathlib

/-!
Each unit eigenvector is the image of its rescaling by the reciprocal eigenvalue. Finitely many small balls cover these images and each contains at most one vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283383.main := by
  intro H _ _ _ R M hr hm
  have nz (μ : ℂ) (h : 1 / M ≤ ‖μ‖) : μ ≠ 0 :=
    norm_pos_iff.mp ((one_div_pos.mpr hm).trans_le h)
  constructor
  · intro μ h
    exact ContinuousLinearMap.finite_dimensional_eigenspace hr μ (nz μ h)
  · intro ι e μ he hev hμ
    obtain ⟨K, hk, hs⟩ := hr.image_closedBall_subset_compact (f := R.toLinearMap) M
    obtain ⟨t, _, ht, hc⟩ := hk.finite_cover_balls (show (0 : ℝ) < 1 / 2 by norm_num)
    have cover (i : ι) : ∃ x : t, dist (e i) x.val < 1 / 2 := by
      have hi : e i ∈ K := by
        apply hs
        refine ⟨(μ i)⁻¹ • e i, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, he.1, mul_one]
          rw [inv_le_comm₀ (norm_pos_iff.mpr (nz _ (hμ i))) hm, ← one_div]
          exact hμ i
        · change R _ = _
          rw [map_smul, hev, inv_smul_smul₀ (nz _ (hμ i))]
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hc hi)
      obtain ⟨hxt, hxi⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨x, hxt⟩, hxi⟩
    choose f hf using cover
    have : Finite t := ht
    apply Finite.of_injective f
    intro i j hij
    by_contra hne
    have h := hf i
    rw [hij] at h
    have hd := dist_triangle_right (e i) (e j) (f j).val
    have hd' : dist (e i) (e j) < 1 := by linarith [hf j]
    have heq : dist (e i) (e j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), he.inner_eq_zero hne, he.1, he.1]
      norm_num
    nlinarith [dist_nonneg (x := e i) (y := e j)]
