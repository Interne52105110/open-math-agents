import OMAStatements.S_arxiv_1904_10315
import Mathlib

/-!
Let S be the rescaled binomial series; since β² = -1 the rescaling factor is -8 and
S² = rescale (B(1/2)²) = rescale (1 + X) = 1 - 8X. The candidate R = (4βX + αS)(1-4X)⁻¹
satisfies the quadratic equation by a ring identity, and has constant coefficient α.
Any solution L satisfies L²(1-4X) - 8βXL + 4X - 1 = 0, so for two solutions
(L-R)((L+R)(1-4X) - 8βX) = 0, and the second factor has constant coefficient 2α ≠ 0.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10315.main := by
  intro α β hα hβ L
  set S : PowerSeries ℂ := rescale (4 * (β ^ 2 - 1)) (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ))
    with hSdef
  have hB : (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 : ℂ) + 1 / 2 = ((1 : ℕ) : ℂ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hS : S ^ 2 = 1 - 8 * X := by
    rw [hSdef, ← map_pow, hB, map_add, map_one, rescale_X, hβ,
      show (4 * ((-1 : ℂ) - 1)) = -8 by norm_num, map_neg, map_ofNat]
    ring
  have hSc : constantCoeff S = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.binomialSeries_constantCoeff]
  have hR : OMA.S_arxiv_1904_10315.rootFormula α β
      = (4 * C β * X + C α * S) * (1 - 4 * X)⁻¹ := by
    rw [OMA.S_arxiv_1904_10315.rootFormula, map_mul, map_ofNat]
  have ha : C α * C α = 1 := by rw [← map_mul, ← sq, hα, map_one]
  have hb : C β * C β = -1 := by rw [← map_mul, ← sq, hβ, map_neg, map_one]
  have hD0 : constantCoeff (1 - 4 * X : PowerSeries ℂ) ≠ 0 := by simp
  have hu : (1 - 4 * X : PowerSeries ℂ) * (1 - 4 * X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hD0
  have hRc : constantCoeff (OMA.S_arxiv_1904_10315.rootFormula α β) = α := by
    simp [hR, hSc, PowerSeries.constantCoeff_inv]
  have hReq : OMA.S_arxiv_1904_10315.rootFormula α β ^ 2 - 1
      = 4 * X * (OMA.S_arxiv_1904_10315.rootFormula α β + C β) ^ 2 := by
    rw [hR]
    linear_combination ((1 - 4 * X)⁻¹ ^ 2 * (16 * X ^ 2 - 4 * X)) * hb
      + ((1 - 4 * X)⁻¹ ^ 2 * (1 - 4 * X) * S ^ 2) * ha
      + ((1 - 4 * X)⁻¹ ^ 2 * (1 - 4 * X)) * hS
      + ((1 - 4 * X) * (1 - 4 * X)⁻¹ + 1 + 4 * X * C β * (2 * (4 * C β * X + C α * S)
        * (1 - 4 * X)⁻¹ + C β * (1 + (1 - 4 * X) * (1 - 4 * X)⁻¹))) * hu
  constructor
  · rintro ⟨hc, hL⟩
    have hprod : (L - OMA.S_arxiv_1904_10315.rootFormula α β)
        * ((L + OMA.S_arxiv_1904_10315.rootFormula α β) * (1 - 4 * X) - 8 * C β * X) = 0 := by
      linear_combination hL - hReq
    rcases mul_eq_zero.1 hprod with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have h3 : α + α = 0 := by simpa [hc, hRc] using congrArg constantCoeff h
      have h4 : α = 0 := by linear_combination h3 / 2
      rw [h4] at hα
      norm_num at hα
  · rintro rfl
    exact ⟨hRc, hReq⟩
