import OMAStatements.S_arxiv_2608_28484
import Mathlib

/-!
Split the sum over the sigma type into a sum over permutations and a sum over the choices of
edges. For a fixed permutation, the inner sum of products is the product of the sums
(`Fintype.prod_sum`), which is the corresponding term of the permanent.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  rw [Fintype.sum_sigma]
  unfold Matrix.permanent
  exact Finset.sum_congr rfl fun σ _ => (Fintype.prod_sum fun j e => w (σ j) j e).symm
