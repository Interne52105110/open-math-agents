import OMAStatements.S_arxiv_1804_03165
import Mathlib

/-!
Mapping by a ring hom commutes with matrix products, so the square of the specialized
differential is the image of the curvature scalar matrix. Its image under the specialization
is `∑ i, (X (a i) - X (b i)) * ∑ j < n, X (a i) ^ j * X (b i) ^ (n - 1 - j)
= ∑ i, X (a i) ^ n - ∑ i, X (b i) ^ n`, which is zero since `a` and `b` are permutations.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  rw [← Matrix.map_mul, curvature]
  have hg : ∀ x y : MvPolynomial I ℚ,
      (x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) = x ^ n - y ^ n :=
    fun x y => (Commute.all x y).mul_geom_sum₂ n
  have hc : OMA.S_arxiv_1804_03165.specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [map_sum, map_mul, map_sub, OMA.S_arxiv_1804_03165.specialize, coe_eval₂Hom,
      eval₂_X, Sum.elim_inl, Sum.elim_inr, hg, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact (Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n)).trans
      (Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n)).symm
  simp only [Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero (OMA.S_arxiv_1804_03165.specialize a b n)), hc,
    Matrix.diagonal_zero]
