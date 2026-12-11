import OMAStatements.S_mo_510933
import Mathlib

/-!
The explicit solution 14068^5 + 6237^5 + 5027^5 = 14132^5 + 220^5 (n = 3, k = 5) quoted in the
question is checked numerically, together with the nontriviality conditions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  refine ⟨3, 5, by norm_num, by norm_num, ![14068, 6237, 5027], ![14132, 220], ?_⟩
  unfold OMA.S_mo_510933.NontrivialSolution
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ]
