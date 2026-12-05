import OMAStatements.S_mo_219262
import Mathlib

/-!
With w = ζ^d we have w^N = 1 and w ≠ 1, so the geometric sum of w^k over range N times
(w - 1) equals w^N - 1 = 0, hence the sum vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hw : (ζ ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have hs : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k := by
    simp only [pow_mul]
  rw [hs]
  have hg := geom_sum_mul (ζ ^ d) N
  rw [hw, sub_self] at hg
  exact (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hd)
