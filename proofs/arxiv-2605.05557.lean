import OMAStatements.S_arxiv_2605_05557
import Mathlib

/-!
Both inequalities are infimum bookkeeping. The right sides are rewritten as infima (multiplication
by a finite nonzero constant and addition commute with infima in the extended nonnegative reals).
For the first part, each admissible path is sent forward. For the second, each admissible target
path q is pulled back and capped with the connector paths px and py; the budget of the composite
is at most a + 2 eps and its area is bounded termwise.
-/

open OMA.S_arxiv_2605_05557 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05557.main := by
  intro _ _ S T F forward ε η scale scale_pos scale_finite forwardBudget forwardArea a x y
  refine ⟨?_, ?_⟩
  · unfold sweptDistance
    rw [ENNReal.mul_iInf_of_ne scale_pos scale_finite, ENNReal.iInf_add]
    refine le_iInf fun p => ?_
    exact (iInf_le (fun q : {q : T.Path (F x) (F y) // T.budget q ≤ a + ε} => T.area q.1)
      ⟨forward p.1, (forwardBudget p.1).trans (add_le_add p.2 le_rfl)⟩).trans (forwardArea p.1)
  · intro _ backward η' scale' h0 h1 bB bA _ ax ay κx κy px py bx by' cx cy
    unfold sweptDistance
    rw [ENNReal.mul_iInf_of_ne h0 h1, ENNReal.iInf_add, ENNReal.iInf_add, ENNReal.iInf_add]
    refine le_iInf fun q => ?_
    have hb : S.budget (S.concat px (S.concat (backward q.1) py)) ≤ a + 2 * ε := by
      rw [S.concat_budget, S.concat_budget]
      refine max_le (bx.trans (add_le_add ax le_rfl))
        (max_le ?_ (by'.trans (add_le_add ay le_rfl)))
      calc S.budget (backward q.1) ≤ T.budget q.1 + ε := bB q.1
        _ ≤ a + ε + ε := add_le_add q.2 le_rfl
        _ = a + 2 * ε := by rw [two_mul, add_assoc]
    refine (iInf_le (fun r : {r : S.Path x y // S.budget r ≤ a + 2 * ε} => S.area r.1)
      ⟨_, hb⟩).trans ?_
    show S.area (S.concat px (S.concat (backward q.1) py)) ≤ _
    rw [S.concat_area, S.concat_area]
    calc S.area px + (S.area (backward q.1) + S.area py)
        ≤ κx + (scale' * T.area q.1 + η' + κy) := add_le_add cx (add_le_add (bA q.1) cy)
      _ = scale' * T.area q.1 + η' + κx + κy := by ring
