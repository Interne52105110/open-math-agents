import OMAStatements.S_mo_343200
import Mathlib

/-!
The alternating sum equals the value at `n` of a rational polynomial whose coefficient of
degree `d` is `r * integral (c ^ d) / d!`, which is positive. So the polynomial is nonzero,
has finitely many roots, and does not vanish at large natural numbers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343200.main := by
  intro A _ _ d r c u integral h hr hpos hu hsum
  let p : Polynomial ℚ := ∑ j ∈ Finset.range (d+1),
    Polynomial.C (integral (u * c ^ j) / (j.factorial : ℚ)) * Polynomial.X ^ j
  have heval : ∀ n : ℕ, (∑ k ∈ Finset.range (d+1), (-1 : ℚ) ^ k * h n k) = p.eval (n : ℚ) := by
    intro n
    rw [hsum n, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hcoef : p.coeff d = integral (u * c ^ d) / d.factorial := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hp : p ≠ 0 := by
    intro h0
    have h1 : p.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hcoef, hu] at h1
    have h2 : 0 < (r : ℚ) * integral (c ^ d) / d.factorial :=
      div_pos (mul_pos (Nat.cast_pos.mpr hr) hpos) (Nat.cast_pos.mpr (Nat.factorial_pos d))
    linarith
  obtain ⟨M, hM⟩ := Polynomial.exists_max_root p hp
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, fun n hn => ?_⟩
  rw [heval n]
  intro h0
  have h3 := hM (n : ℚ) h0
  have h4 : (N : ℚ) ≤ n := by exact_mod_cast hn
  linarith
