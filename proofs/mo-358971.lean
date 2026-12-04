import OMAStatements.S_mo_358971
import Mathlib

/-! For `i ≠ j` in `Fin 4` one checks `ends i j 0 - ends i j 1 + ends i j 2 - ends i j 3 = 2 * sign i j`
(sixteen cases). Summing over the arcs of `e` gives twice the left side, and `2 * m / 2 = m`. -/

theorem OMA.solution : type_of% @OMA.S_mo_358971.main := by
  intro E _ side A _ p q geom hpq hg e
  have key : ∀ i j : Fin 4, i ≠ j →
      OMA.S_mo_358971.ends i j 0 - OMA.S_mo_358971.ends i j 1
        + OMA.S_mo_358971.ends i j 2 - OMA.S_mo_358971.ends i j 3
        = 2 * OMA.S_mo_358971.sign i j := by
    decide
  have hsum : ((geom (side e 0) : ℤ) - geom (side e 1) + geom (side e 2) - geom (side e 3))
      = 2 * ∑ a, OMA.S_mo_358971.sign (p e a) (q e a) := by
    rw [hg e 0, hg e 1, hg e 2, hg e 3, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => key _ _ (hpq e a)
  rw [hsum]
  exact (Int.mul_ediv_cancel_left _ (by decide)).symm
