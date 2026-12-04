import OMAStatements.S_mo_384376
import Mathlib

/-!
The exponential gives a homeomorphism between ℝ and (0, ∞), hence (0, ∞) × ℝ ≃ₜ ℝ × ℝ.
For f r = r⁻¹ we have f'' r = 2 / r ^ 3, so -f''/f = -2 / r ^ 2, which tends to -∞ as r → 0⁺.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384376.main := by
  refine ⟨⟨(Real.expOrderIso.toHomeomorph.symm).prodCongr (Homeomorph.refl ℝ)⟩,
    fun r => r⁻¹, ?_, fun r hr => inv_pos.mpr hr, ?_⟩
  · exact (contDiffOn_inv ℝ).mono (fun x hx => ne_of_gt hx)
  · intro δ hδ B hB
    have hd : deriv (fun r : ℝ => r⁻¹) = fun r => -(r ^ 2)⁻¹ := by
      funext x
      exact deriv_inv
    have hval : ∀ r : ℝ, 0 < r → -(deriv (deriv (fun r : ℝ => r⁻¹)) r) / r⁻¹ = -(2 / r ^ 2) := by
      intro r hr
      have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 / r ^ 3) r :=
        ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg.congr_deriv (by
          field_simp
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          ring)
      rw [hd, h2.deriv, div_eq_iff (inv_ne_zero hr.ne')]
      ring
    set r := min (δ / 2) (1 / (B + 1)) with hrdef
    have hr0 : 0 < r := lt_min (by linarith) (by positivity)
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr1 : r * (B + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by linarith)]
      exact min_le_right _ _
    refine ⟨r, ⟨hr0, hrδ⟩, ?_⟩
    rw [hval r hr0, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 hB]
