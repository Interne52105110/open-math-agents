import OMAStatements.S_mo_264220
import Mathlib

/-!
Applying each functional equation twice gives `Λ s₀ = ω * conj ω * Λ s₀`, resp.
`Λ s₀ = ω * ω * Λ s₀`, and `Λ s₀ ≠ 0` can be cancelled.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  intro Λ ω hs
  obtain ⟨s₀, hs₀⟩ := hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h s₀
    have h2 := h (1 - starRingEnd ℂ s₀)
    rw [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at h2
    rw [h2, map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj'] at h1
    have h3 : ((‖ω‖ : ℂ) ^ 2 - 1) * Λ s₀ = 0 := by linear_combination -h1
    have h4 : (‖ω‖ : ℂ) ^ 2 - 1 = 0 := (mul_eq_zero.mp h3).resolve_right hs₀
    have h5 : ‖ω‖ ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp h4
    have h6 : 0 ≤ ‖ω‖ := norm_nonneg ω
    nlinarith
  · have h1 := h s₀
    have h2 := h (1 - s₀)
    rw [sub_sub_cancel, h1] at h2
    have h3 : (ω * ω - 1) * Λ s₀ = 0 := by linear_combination -h2
    have h4 : ω * ω - 1 = 0 := (mul_eq_zero.mp h3).resolve_right hs₀
    exact mul_self_eq_one_iff.mp (sub_eq_zero.mp h4)
