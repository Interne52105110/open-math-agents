import OMAStatements.S_mo_160113
import Mathlib

/-!
Continuous absolute inner products are integrable on the compact sphere. Their zero sets are closed, so almost everywhere vanishing is equivalent to vanishing on the support.
-/

open OMA.S_mo_160113 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n _ _ μ _
  let f (v : EuclideanSpace ℝ (Fin (n + 1))) (x : Sphere n) := |@inner ℝ _ _ x.val v|
  have hc (v) : Continuous (f v) := by unfold f; fun_prop
  have hi (v) : Integrable (f v) μ := (hc v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hz (v) : cosineTransform μ v = 0 ↔ ∀ x ∈ μ.support, @inner ℝ _ _ x.val v = 0 := by
    change (∫ x, f v x ∂μ) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hi v)]
    constructor
    · intro h x hx
      have hs : μ.support ⊆ {y | f v y = 0} :=
        Measure.support_subset_of_isClosed (isClosed_eq (hc v) continuous_const) h
      exact abs_eq_zero.mp (hs hx)
    · intro h
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      exact abs_eq_zero.mpr (h x hx)
  refine ⟨fun _ => integral_nonneg fun _ => abs_nonneg _, ?_, ?_, ?_⟩
  · intro c v
    simp only [cosineTransform, inner_smul_right, abs_mul, integral_const_mul]
  · intro v w
    change (∫ x, f (v+w) x ∂μ) ≤ (∫ x, f v x ∂μ) + ∫ x, f w x ∂μ
    rw [← integral_add (hi v) (hi w)]
    apply integral_mono (hi _) ((hi v).add (hi w))
    intro x
    simp only [f, Pi.add_apply, inner_add_right]
    exact abs_add_le _ _
  · simp_rw [hz]
    constructor
    · intro h v hv
      by_contra! hzero
      exact hv (h v hzero)
    · intro h v hv
      by_contra hn
      obtain ⟨x, hx, hne⟩ := h v hn
      exact hne (hv x hx)
