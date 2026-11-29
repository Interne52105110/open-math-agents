import Mathlib

/-!
# A280352: Expansion of Sum_{k>=1} (x/(1 - x))^(k*(k+1)/2)

Source: https://oeis.org/A280352
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A280352(n) (offset 1) is the number of compositions of `n` into a triangular number of parts:
1, 1, 2, 4, 7, 12, 22, 43, 85, 164, 308, 573, ... Explicitly
`a(n) = Sum_{k >= 1} binomial(n-1, k*(k+1)/2 - 1)`.

Conjecture (Jerzy R Borysowicz, Jan 14 2023): `a(n+1)/a(n) ~ 2`, i.e. the ratio of consecutive
terms tends to 2.

Formalization notes:
* The sum is written over `j = k - 1` in `0, ..., n-1`; the terms with `k*(k+1)/2 > n` are zero
  binomial coefficients, so the range does not matter. This reproduces all listed terms.
* The second conjecture of the entry (about `a(n)*sqrt(n)/2^(n-1)`) is not stated here.
-/

namespace OMA.S_oeis_a280352

/-- A280352(n) = `∑_{k ≥ 1} C(n-1, k(k+1)/2 - 1)`, written with `j = k - 1`. -/
def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (n - 1).choose ((j + 1) * (j + 2) / 2 - 1)

/-- `a(n+1)/a(n)` tends to 2. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a280352
