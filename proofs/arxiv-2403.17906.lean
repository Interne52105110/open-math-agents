import OMAStatements.S_arxiv_2403_17906
import Mathlib

/-!
The map p ↦ (p.1 / c, (p.2 - I u) / c) with c = v - u is an affine equivalence (a scaling followed by a
translation). Expanding the 2 × 2 determinant shows that the spectral polynomial of the image point is the
spectral polynomial of p divided by c ^ 2, so the two curves correspond.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906.main := by
  intro A u v huv
  have hc : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have key : ∀ w μ : ℂ, OMA.S_arxiv_2403_17906.spectral A 0 1 (w / (v - u))
      ((μ - Complex.I * u) / (v - u)) = OMA.S_arxiv_2403_17906.spectral A u v w μ / (v - u) ^ 2 := by
    intro w μ
    simp only [OMA.S_arxiv_2403_17906.spectral, Matrix.det_fin_two]
    simp
    field_simp
    ring
  have e1 : ∀ z : ℂ, (v - u) * z / (v - u) = z := fun z => mul_div_cancel_left₀ z hc
  have e2 : ∀ z : ℂ, ((v - u) * z + Complex.I * u - Complex.I * u) / (v - u) = z := by
    intro z
    rw [add_sub_cancel_right, mul_div_cancel_left₀ z hc]
  let φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.smulOfNeZero ℂ (ℂ × ℂ) (v - u)⁻¹ (inv_ne_zero hc)).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℂ (ℂ × ℂ) (0, -(Complex.I * u) / (v - u)))
  have hφ : ∀ p : ℂ × ℂ, φ p = (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u)) := by
    intro p
    refine Prod.ext ?_ ?_
    · show (0 : ℂ) + (v - u)⁻¹ * p.1 = p.1 / (v - u)
      ring
    · show -(Complex.I * u) / (v - u) + (v - u)⁻¹ * p.2 = (p.2 - Complex.I * u) / (v - u)
      ring
  refine ⟨φ, hφ, ⟨?_, fun _ _ _ _ h => φ.injective h, ?_⟩⟩
  · intro p hp
    have hp' : p.1 ≠ 0 ∧ OMA.S_arxiv_2403_17906.spectral A u v p.1 p.2 = 0 := hp
    show (φ p).1 ≠ 0 ∧ OMA.S_arxiv_2403_17906.spectral A 0 1 (φ p).1 (φ p).2 = 0
    simp only [hφ p]
    rw [key, hp'.2, zero_div]
    exact ⟨div_ne_zero hp'.1 hc, rfl⟩
  · intro q hq
    have hq' : q.1 ≠ 0 ∧ OMA.S_arxiv_2403_17906.spectral A 0 1 q.1 q.2 = 0 := hq
    refine ⟨((v - u) * q.1, (v - u) * q.2 + Complex.I * u), ?_, ?_⟩
    · have h := key ((v - u) * q.1) ((v - u) * q.2 + Complex.I * u)
      rw [e1, e2, hq'.2] at h
      exact ⟨mul_ne_zero hc hq'.1,
        (div_eq_zero_iff.mp h.symm).resolve_right (pow_ne_zero 2 hc)⟩
    · rw [hφ]
      exact Prod.ext (e1 q.1) (e2 q.2)
