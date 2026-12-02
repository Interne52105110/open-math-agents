import OMAStatements.S_arxiv_2611_05527
import Mathlib

/-!
The derivative of the sum is the sum of the derivatives and the derivative of the affine part is
`L`, so the divergences add and the affine part contributes zero. The divergence of the convex
differentiable function `G` is nonnegative, by the one-variable fact that the derivative of a
convex function at a point is at most the slope of a secant, applied along the segment from
`x` to `y`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hconv x y H
  have hHy : H y = F y + G y + (L y + c) := rfl
  have hHx : H x = F x + G x + (L x + c) := rfl
  have hH : fderiv ℝ H x = fderiv ℝ F x + fderiv ℝ G x + L :=
    (((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)).fderiv
  have hGle : fderiv ℝ G x (y - x) ≤ G y - G x := by
    have hg := hconv.comp_affineMap (AffineMap.lineMap x y)
    rw [Set.preimage_univ] at hg
    have hx0 : (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) 0 = x :=
      AffineMap.lineMap_apply_zero x y
    have hGx : HasFDerivAt G (fderiv ℝ G x)
        ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) 0) := by
      rw [hx0]
      exact (hG x).hasFDerivAt
    have hd := hGx.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
    have h3 := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
    simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero, sub_zero, div_one] at h3
    exact h3
  have e : OMA.S_arxiv_2611_05527.divergence H y x =
      OMA.S_arxiv_2611_05527.divergence F y x + OMA.S_arxiv_2611_05527.divergence G y x := by
    unfold OMA.S_arxiv_2611_05527.divergence
    rw [hH, hHy, hHx]
    simp only [add_apply, map_sub]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have hGnn : 0 ≤ OMA.S_arxiv_2611_05527.divergence G y x := by
    unfold OMA.S_arxiv_2611_05527.divergence
    linarith
  linarith
