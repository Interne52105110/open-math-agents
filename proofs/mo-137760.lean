import OMAStatements.S_mo_137760
import Mathlib

/-!
Take a single cell, with exponential weights two and one.
The negative exponents then contribute a reciprocal.
-/

open OMA.S_mo_137760 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137760.main) := by
  intro h
  let D : YoungDiagram := ⟨{(0, 0)}, by
    intro b a hab hb
    simp only [Finset.mem_coe, Finset.mem_singleton] at hb ⊢
    subst b
    exact le_antisymm hab (show (⊥ : ℕ × ℕ) ≤ a from bot_le)⟩
  have hr : D.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  have hc : D.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card]
    rfl
  have e := h D (Finset.singleton_nonempty _) (Complex.log 2) 0
  have hd : D.cells = {(0, 0)} := rfl
  norm_num [hd, boxWeight, arm, leg, hr, hc, Complex.exp_neg, Complex.exp_log] at e
