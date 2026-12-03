import OMAStatements.S_mo_233553
import Mathlib

/-!
Finite check. A message is determined by its five coordinates, so we reduce to five scalar
variables in ZMod 2 and check all 32 cases by kernel computation. The message (1,1,0,0,0)
gives a codeword of weight exactly four.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233553.main := by
  have key : ∀ a b c d e : ZMod 2, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) →
      4 ≤ OMA.S_mo_233553.weight (OMA.S_mo_233553.gen ![a, b, c, d, e]) := by
    decide +kernel
  refine ⟨fun x hne => ?_, ⟨![1, 1, 0, 0, 0], by decide +kernel⟩⟩
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    ext i; fin_cases i <;> rfl
  rw [hx]
  apply key
  rintro ⟨h0, h1, h2, h3, h4⟩
  apply hne
  rw [hx, h0, h1, h2, h3, h4]
  ext i; fin_cases i <;> rfl
