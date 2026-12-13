import OMAStatements.S_mo_42484
import Mathlib

/-!
Telescope differences, expand the discrete product rule, and iterate the multiplicative recurrence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_42484.main := by
  intro R _ f g n
  refine ⟨Finset.sum_range_sub f n, ?_, ?_, ?_⟩
  · intro G h
    simp_rw [← h]
    rw [Finset.sum_range_sub]
    ring
  · rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (Finset.sum_range_sub (fun k => f k * g k) n)
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro G h
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, Finset.prod_range_succ, mul_assoc]
