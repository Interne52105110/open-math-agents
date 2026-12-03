import OMAStatements.S_arxiv_2302_01156
import Mathlib

/-!
Expand the product of the two finite sums into a double sum, integrate term by term (each term
is integrable by hypothesis), and use the covariance hypothesis: only the diagonal terms `j = i`
survive, each contributing `kernel i x y`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hint hcov x y
  have h1 : ∀ ω, OMA.S_arxiv_2302_01156.bandField T a n x ω
        * OMA.S_arxiv_2302_01156.bandField T a n y ω
      = OMA.S_arxiv_2302_01156.normalization a n ^ 2
        * ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    intro ω
    have h2 : (∑ l ∈ Finset.Icc a n, T l x ω) * (∑ l ∈ Finset.Icc a n, T l y ω)
        = ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω :=
      Finset.sum_mul_sum _ _ _ _
    rw [← h2]
    unfold OMA.S_arxiv_2302_01156.bandField
    ring
  simp only [h1]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hint i j x y))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint i j x y)]
  simp only [hcov]
  rw [Finset.sum_ite_eq', if_pos hi]
