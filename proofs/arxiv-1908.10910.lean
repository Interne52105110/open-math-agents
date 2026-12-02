import OMAStatements.S_arxiv_1908_10910
import Mathlib

/-!
With w = sqrt (1 - s ^ 2) > 0 and w ^ 2 = 1 - s ^ 2, the derivative of Q is p * (-s / w) + q.
Then Q - s Q' = p (w ^ 2 + s ^ 2) / w = p / w and 1 + s Q + (1 - s ^ 2) Q' = 1 + q, which give
both closed forms by field algebra.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp _hq hs1 hs2
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (1 - s ^ 2) := ⟨_, rfl⟩
  have hwpos : 0 < w := hw ▸ Real.sqrt_pos.mpr hpos
  have hw2 : w ^ 2 = 1 - s ^ 2 := by
    rw [hw]
    exact Real.sq_sqrt hpos.le
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s :=
    (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
  have hQ := (((hpow.const_sub 1).sqrt hpos.ne').const_mul p).add
    ((hasDerivAt_id' s).const_mul q)
  have hd : deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s = p * (-(2 * s) / (2 * w)) + q * 1 := by
    rw [hw]
    exact hQ.deriv
  have hN : OMA.S_arxiv_1908_10910.sprayQ p q s - s * deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s
      = p / w := by
    rw [hd]
    unfold OMA.S_arxiv_1908_10910.sprayQ
    rw [← hw]
    linear_combination (p * w⁻¹) * hw2 - (p * w) * mul_inv_cancel₀ hwpos.ne'
  have hD : 2 * (1 + s * OMA.S_arxiv_1908_10910.sprayQ p q s +
      (1 - s ^ 2) * deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s) = 2 * (1 + q) := by
    rw [hd]
    unfold OMA.S_arxiv_1908_10910.sprayQ
    rw [← hw]
    linear_combination (2 * p * s * w⁻¹) * hw2 - (2 * p * s * w) * mul_inv_cancel₀ hwpos.ne'
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_1908_10910.sprayTheta
    rw [hN, hD, ← hw, div_div, mul_comm w]
  · rw [hN, hd, ← hw, div_div_eq_mul_div]
    linear_combination (-s * p * p⁻¹) * mul_inv_cancel₀ hwpos.ne' - s * mul_inv_cancel₀ hp
