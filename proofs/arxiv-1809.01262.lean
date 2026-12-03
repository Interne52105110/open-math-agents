import OMAStatements.S_arxiv_1809_01262
import Mathlib

/-!
Evaluate both sides of the hypothesis at `ν`. The left side gives `K ν`; on the right each
layer `layer height μ` evaluated at `ν` is `X ^ height μ ν` when `ν ≤ μ` and `0` otherwise,
so the right side becomes the claimed sum over `μ ≥ ν`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have h1 := DFunLike.congr_fun h ν
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    OMA.S_arxiv_1809_01262.layer, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mem_filter, true_and] at h1
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> ring
