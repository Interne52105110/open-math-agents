import OMAStatements.S_mo_349838
import Mathlib

/-!
Forward direction: take `h = 0`, where the cosine factor is `1`.
Backward direction: the constant function `f = 2π` is nonzero, periodic, smooth and analytic,
and `cos (h * 2π) = 1` for every natural `h`, so every integral is the zero-frequency one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  have fwd : ∀ f : ℝ → ℝ, (∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0) →
      (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0 := by
    intro f hf
    have h0 := hf 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one] at h0
    exact h0
  have bwd : (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0 →
      ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ s : ℂ)) *
          (Real.cos ((h : ℝ) * (fun _ : ℝ => 2 * Real.pi) s) : ℂ)) = 0 := by
    intro h0 h
    simp only [Real.cos_nat_mul_two_pi, Complex.ofReal_one, mul_one]
    exact h0
  have hne : (fun _ : ℝ => 2 * Real.pi) ≠ 0 := fun hf =>
    (mul_pos two_pos Real.pi_pos).ne' (congrFun hf 0)
  refine ⟨⟨fun ⟨f, _, _, _, hf⟩ => fwd f hf, fun h0 =>
    ⟨fun _ => 2 * Real.pi, fun _ => rfl, contDiff_const, hne, bwd h0⟩⟩,
    ⟨fun ⟨f, _, _, _, hf⟩ => fwd f hf, fun h0 =>
    ⟨fun _ => 2 * Real.pi, fun _ => rfl, analyticOnNhd_const, hne, bwd h0⟩⟩⟩
