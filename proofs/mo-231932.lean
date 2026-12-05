import OMAStatements.S_mo_231932
import Mathlib

/-!
Unfold the two maps and split on the threshold. Below p the residual is x / p, above it
(x - p) / (1 - p); both lie in [0,1) and decoding undoes the scaling. Conversely
p * u lies below p and p + (1 - p) * u does not, so encoding recovers (b, u).
-/

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have h1p : (1:ℝ) - p ≠ 0 := (sub_pos.2 hp1).ne'
  refine ⟨fun x hx0 hx1 => ?_, fun b u hu0 hu1 => ?_⟩
  · unfold OMA.S_mo_231932.enc
    split_ifs with h
    · refine ⟨div_nonneg hx0 hp.le, (div_lt_one hp).2 h, ?_⟩
      show p * (x / p) = x
      exact mul_div_cancel₀ x hp.ne'
    · rw [not_lt] at h
      refine ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
      show p + (1 - p) * ((x - p) / (1 - p)) = x
      rw [mul_div_cancel₀ _ h1p]
      ring
  · cases b
    · show 0 ≤ p + (1 - p) * u ∧ p + (1 - p) * u < 1 ∧
        OMA.S_mo_231932.enc p (p + (1 - p) * u) = (false, u)
      have h0 : 0 ≤ (1 - p) * u := mul_nonneg (by linarith) hu0
      have h2 : (1 - p) * u < (1 - p) * 1 := mul_lt_mul_of_pos_left hu1 (by linarith)
      refine ⟨by linarith, by linarith, ?_⟩
      unfold OMA.S_mo_231932.enc
      rw [if_neg (not_lt.2 (by linarith)), show p + (1 - p) * u - p = (1 - p) * u by ring,
        mul_div_cancel_left₀ u h1p]
    · show 0 ≤ p * u ∧ p * u < 1 ∧ OMA.S_mo_231932.enc p (p * u) = (true, u)
      have h2 : p * u < p * 1 := mul_lt_mul_of_pos_left hu1 hp
      refine ⟨mul_nonneg hp.le hu0, by linarith, ?_⟩
      unfold OMA.S_mo_231932.enc
      rw [if_pos (by linarith), mul_div_cancel_left₀ u hp.ne']
