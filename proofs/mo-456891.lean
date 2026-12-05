import OMAStatements.S_mo_456891
import Mathlib

/-!
For each fixed `x`, translation `y ↦ x + y` is a bijection of `G`, so the inner sum equals
`∑ z, f z`. The outer sum of a constant gives `card G` times it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, (∑ y : G, f (x + y)) = ∑ z : G, f z := fun x =>
    Equiv.sum_comp (Equiv.addLeft x) f
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
