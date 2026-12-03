import OMAStatements.S_mo_282095
import Mathlib

/-!
Part 1 is a set-membership computation. Part 2: by strong induction on the number of
remaining vertices, a position is winning iff some move leads to a position of nimber 0,
which by definition of the mex is iff its own nimber is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨fun chosen v _ => ?_, fun chosen => ?_⟩
  · ext w
    simp only [OMA.S_mo_282095.available, OMA.S_mo_282095.afterMove, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]
    tauto
  · have key : ∀ n, ∀ R : Finset V, R.card = n →
        (OMA.S_mo_282095.Winning G R ↔ OMA.S_mo_282095.nimber G R ≠ 0) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro R hR
        rw [OMA.S_mo_282095.Winning, OMA.S_mo_282095.nimber, OMA.S_mo_282095.mex, ne_eq,
          Nat.find_eq_zero, not_not, Finset.mem_image]
        simp only [Finset.mem_attach, true_and]
        refine exists_congr fun v => ?_
        have hlt : (OMA.S_mo_282095.afterMove G R v).card < n := by
          rw [← hR]
          exact lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem v.property)
        rw [ih _ hlt _ rfl, not_not]
    exact key _ _ rfl
