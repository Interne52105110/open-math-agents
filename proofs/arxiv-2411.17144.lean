import OMAStatements.S_arxiv_2411_17144
import Mathlib

/-!
Telescoping: `(1 - T 1) * ∑ j < p, T (j - i) = T (-i) - T (p - i)` by induction on `p`.
Substituting this row by row into the right side and writing `T (M + p - i) = T M * T (p - i)`,
`T (M - i) = T M * T (-i)` on the left, both sides become the same expression.
-/

open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have term : ∀ (i p : ℕ), (1 - (T 1 : LaurentPolynomial ℤ)) *
      ∑ j ∈ Finset.range p, T ((j : ℤ) - i) = T (-(i : ℤ)) - T ((p : ℤ) - i) := by
    intro i p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [show ((p + 1 : ℕ) : ℤ) - i = 1 + ((p : ℤ) - i) by push_cast; ring, T_add]
      ring
  have e : ∀ i : ℕ, (T (M + (parts i : ℤ) - i) - T (M - i) : LaurentPolynomial ℤ) =
      T M * (T ((parts i : ℤ) - i) - T (-(i : ℤ))) := by
    intro i
    rw [show M + (parts i : ℤ) - i = M + ((parts i : ℤ) - i) by ring, T_add, T_sub M]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum,
    show (1 - (T 1 : LaurentPolynomial ℤ)) * (1 - T (-1)) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i) =
      (1 - T (-1)) * ∑ i ∈ Finset.range N,
        ((1 - T 1) * ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) by
      rw [← Finset.mul_sum]; ring,
    Finset.sum_congr rfl (fun i _ => term i (parts i)),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring
