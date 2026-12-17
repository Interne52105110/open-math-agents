import OMAStatements.S_mo_278414
import Mathlib

/-!
The defining parameters represent the periods of every ordered triple.
Recovery would force two distinct first coordinates to agree.
-/

open OMA.S_mo_278414 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  rintro ⟨f, h⟩
  have hc : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n e
    have he := congrArg Complex.re e
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr (r : Roots) := h (1/2) (1/2) 1 r hc rfl
  have e := (hr ⟨2, 1, 0, by norm_num, by norm_num⟩).symm.trans
    (hr ⟨3, 1, 0, by norm_num, by norm_num⟩)
  have he := congrArg Roots.e₁ e
  norm_num at he
