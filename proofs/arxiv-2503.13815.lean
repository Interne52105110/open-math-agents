import OMAStatements.S_arxiv_2503_13815
import Mathlib

/-!
Since `√390 > 19.7` we get `a, τ > 0.97`, hence `a τ ≥ 0.9`. Write `T` for the sum of the squares
of all entries and `P₂ = p₂₃² + p₂₄² + p₂₅² + p₂₆²`. With `v = -(x + y + z + w)` the form equals

`(a τ - 0.9) T + (1 - τ) (x² + P₂) + 0.3 ((z - w)² + (z - v)² + (w - v)²) + 0.2 (x - y)²`
`+ 0.8 P₂ + 0.8 (p₃₄² + p₃₅² + p₃₆²) + 1.8 (p₄₅² + p₄₆² + p₅₆²)`,

a sum of nonnegative terms.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13815.main := by
  intro a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ ha haτ hτ hsum
  have h390 : (197 / 10 : ℝ) < Real.sqrt 390 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ha' : (97 / 100 : ℝ) < a := by linarith
  have hτ' : (97 / 100 : ℝ) < τ := by linarith
  have hprod := mul_pos (sub_pos.mpr ha') (sub_pos.mpr hτ')
  have hs : 0 ≤ a * τ - 9 / 10 := by linarith
  obtain rfl : v = -(x + y + z + w) := by linarith
  have hT : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + (-(x + y + z + w)) ^ 2 +
      2 * (p₂₃ ^ 2 + p₂₄ ^ 2 + p₂₅ ^ 2 + p₂₆ ^ 2 + p₃₄ ^ 2 + p₃₅ ^ 2 +
        p₃₆ ^ 2 + p₄₅ ^ 2 + p₄₆ ^ 2 + p₅₆ ^ 2) := by positivity
  have hP : 0 ≤ x ^ 2 + (p₂₃ ^ 2 + p₂₄ ^ 2 + p₂₅ ^ 2 + p₂₆ ^ 2) := by positivity
  have k1 := mul_nonneg hs hT
  have k2 := mul_nonneg (sub_nonneg.mpr hτ.le) hP
  unfold OMA.S_arxiv_2503_13815.b₁
  linarith [sq_nonneg (z - w), sq_nonneg (z + (x + y + z + w)), sq_nonneg (w + (x + y + z + w)),
    sq_nonneg (x - y), sq_nonneg p₂₃, sq_nonneg p₂₄, sq_nonneg p₂₅, sq_nonneg p₂₆, sq_nonneg p₃₄,
    sq_nonneg p₃₅, sq_nonneg p₃₆, sq_nonneg p₄₅, sq_nonneg p₄₆, sq_nonneg p₅₆]
