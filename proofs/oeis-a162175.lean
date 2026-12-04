import OMAStatements.S_oeis_a162175
import Mathlib

/-!
Write `g` for the gap, `m` for the reduced prime and `w` for the weight. The classification gives
`g < w` and `w ≤ m / w`, so `(g + 1) ^ 2 ≤ w ^ 2 ≤ m`. Taking square roots gives `g + 1 ≤ √m`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  rintro n ⟨-, w, hgw, -, -, hle⟩
  have hw : 0 < w := by omega
  have h1 : w * w ≤ OMA.S_oeis_a162175.reducedPrime n := (Nat.le_div_iff_mul_le hw).mp hle
  have h2 : (OMA.S_oeis_a162175.primeGap n + 1) * (OMA.S_oeis_a162175.primeGap n + 1) ≤
      OMA.S_oeis_a162175.reducedPrime n :=
    le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt hgw) (Nat.succ_le_of_lt hgw)) h1
  have h3 : ((OMA.S_oeis_a162175.primeGap n : ℝ) + 1) ^ 2 ≤
      (OMA.S_oeis_a162175.reducedPrime n : ℝ) := by
    rw [pow_two]
    exact_mod_cast h2
  have h4 : (OMA.S_oeis_a162175.primeGap n : ℝ) + 1 ≤
      Real.sqrt (OMA.S_oeis_a162175.reducedPrime n : ℝ) :=
    (Real.le_sqrt' (by positivity)).mpr h3
  linarith
