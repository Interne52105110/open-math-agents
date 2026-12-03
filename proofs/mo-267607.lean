import OMAStatements.S_mo_267607
import Mathlib

/-!
If `lam ≤ 2` then `V ≥ x⁴ + y⁴ - 2 x² y² = (x² - y²)² ≥ 0`. If `lam > 2` then
`V(t, t) = -(lam - 2) t⁴`, which is negative at `t = 1` and, for `t ≥ 1` with
`(lam - 2) t = (lam - 2) + |M|`, is at most `-(lam - 2) t < M`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · by_contra hl
    have h1 := h 1 1
    unfold OMA.S_mo_267607.V at h1
    norm_num at h1
    linarith [not_le.mp hl]
  · unfold OMA.S_mo_267607.V
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · have hd : 0 < lam - 2 := by linarith
    obtain ⟨t, ht1, hdt⟩ : ∃ t : ℝ, 1 ≤ t ∧ (lam - 2) * t = lam - 2 + |M| := by
      refine ⟨1 + |M| / (lam - 2), ?_, ?_⟩
      · have h0 := div_nonneg (abs_nonneg M) hd.le
        linarith
      · field_simp
    refine ⟨t, t, ?_⟩
    unfold OMA.S_mo_267607.V
    have h4 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
    have h5 : (lam - 2) * t ≤ (lam - 2) * t ^ 4 := mul_le_mul_of_nonneg_left h4 hd.le
    have h6 := neg_abs_le M
    have h7 : t ^ 4 + t ^ 4 - lam * t ^ 2 * t ^ 2 = -((lam - 2) * t ^ 4) := by ring
    rw [h7]
    linarith
