import OMAStatements.S_mo_319341
import Mathlib

/-!
Evaluate the sum on a single basis vector, then combine real powers of the positive base.
-/

open OMA.S_mo_319341 in
theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro l hl
  have pos (k : ℕ) : 0 < 1 + l k := by linarith [hl k]
  have coeff (s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
      sobolevInner l s u (spectralBasis l s k) = (1 + l k) ^ (s / 2) * u k := by
    unfold sobolevInner
    rw [tsum_eq_single k]
    · simp only [spectralBasis, if_true]
      rw [mul_comm (u k), ← mul_assoc, ← Real.rpow_add (pos k),
        show s + -s / 2 = s / 2 by ring]
    · intro j hj
      simp [spectralBasis, hj]
  refine ⟨?_, ?_, ?_⟩
  · intro s j k
    rw [coeff]
    by_cases h : j = k
    · subst j
      simp only [spectralBasis, if_true, ← Real.rpow_add (pos k)]
      rw [show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
    · simp [spectralBasis, h, Ne.symm h]
  · intro s u
    refine ⟨coeff s u, ?_, ?_⟩
    · apply tsum_congr
      intro k
      rw [coeff, mul_pow, sq, ← Real.rpow_add (pos k), add_halves, sq]
    · intro h
      funext k
      have hk := h k
      rw [coeff] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (pos k) _).ne'
  · intro s t k j
    by_cases h : j = k
    · simp only [spectralBasis, h, if_true, ← Real.rpow_add (pos k)]
      congr 1
      ring
    · simp [spectralBasis, h]
