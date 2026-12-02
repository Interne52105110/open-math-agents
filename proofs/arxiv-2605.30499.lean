import OMAStatements.S_arxiv_2605_30499
import Mathlib

/-!
With `X = -V` the integrand is `|X| * exp (β * X)`: indeed `exp (-V) ^ β = exp (β * X)` and
`log (exp (-V)) = X`. Mathlib proves that `|X| ^ n * exp (β * X)` is integrable whenever `β` lies in the
interior of the set of exponents for which `exp (t * X)` is integrable; take `n = 1`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  have h := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hβ 1
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pow_one, Real.log_exp]
  rw [← Real.exp_mul, mul_comm β, mul_comm]
