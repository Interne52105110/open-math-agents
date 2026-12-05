import OMAStatements.S_mo_36409
import Mathlib

/-!
(1) Expanding the projection `w` of `A (b j)` in the basis gives `⟪b i, w⟫ = ∑ l, C l j * G i l`,
and `⟪b i, w⟫ = ⟪b i, A (b j)⟫` since `b i ∈ V`. (2), (4) are operator-norm bounds, using that
`P` fixes `V`, maps into `V` and does not increase norms. (3) splits
`A x - P (A (P x)) = A (x - P x) + (A - P A) (P x)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_36409.main := by
  intro H _ _ V _ n b A P G J C
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [G, C, J]
    have h1 := V.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (A (b j))
    have h2 : inner ℝ (b i) (V.orthogonalProjectionOnto (A (b j))) =
        ∑ l, b.repr (V.orthogonalProjectionOnto (A (b j))) l * inner ℝ (b i) (b l) := by
      conv_lhs => rw [← b.sum_repr (V.orthogonalProjectionOnto (A (b j)))]
      simp only [inner_sum, real_inner_smul_right]
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mul_comm _ _
  · intro ε hε
    constructor
    · intro h x hx
      have hPx : P x = x := V.starProjection_eq_self_iff.mpr hx
      have e : ((A - P.comp A).comp P) x = A (P x) - P (A (P x)) := rfl
      rw [hPx] at e
      calc ‖A x - P (A x)‖ = ‖((A - P.comp A).comp P) x‖ := by rw [e]
        _ ≤ ‖(A - P.comp A).comp P‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    · intro h
      apply ContinuousLinearMap.opNorm_le_bound _ hε
      intro x
      have e : ((A - P.comp A).comp P) x = A (P x) - P (A (P x)) := rfl
      rw [e]
      calc ‖A (P x) - P (A (P x))‖ ≤ ε * ‖P x‖ := h _ (V.starProjection_apply_mem x)
        _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le x) hε
  · intro x
    have e : ((A - P.comp A).comp P) x = A (P x) - P (A (P x)) := rfl
    have e2 : A x - P (A (P x)) = A (x - P x) + ((A - P.comp A).comp P) x := by
      rw [e, map_sub]
      abel
    rw [e2]
    exact (norm_add_le _ _).trans
      (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
  · intro ε hε
    rw [ContinuousLinearMap.opNorm_le_iff hε]
    rfl
