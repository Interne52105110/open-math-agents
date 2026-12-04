import OMAStatements.S_arxiv_2102_07529
import Mathlib

/-!
Each surgery changes the number of circles by `s x m`, which is `0` for an X-crossing, `-1` for a
merge and `+1` for a split at a Y-crossing. Going from `bottom` to `top` through `left` or through
`right` gives `s a m₁ + s b m₂ = s b m₃ + s a m₄`. The sign identity then follows by checking the
sixty-four cases of the six Boolean parameters.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h1 h2 h3 h4
  have hs : ∀ (x m : Bool) (p q : ℕ), OMA.S_arxiv_2102_07529.surgery x m p q →
      (q : ℤ) - p = if x then (if m then -1 else 1) else 0 := by
    intro x m p q h
    cases x
    · change p = q at h
      show (q : ℤ) - p = 0
      omega
    · cases m
      · change q = p + 1 at h
        show (q : ℤ) - p = 1
        omega
      · change p = q + 1 at h
        show (q : ℤ) - p = -1
        omega
  have e1 := hs a m₁ bottom left h1
  have e2 := hs b m₂ left top h2
  have e3 := hs b m₃ bottom right h3
  have e4 := hs a m₄ right top h4
  have key : (if a then (if m₁ then (-1 : ℤ) else 1) else 0) +
      (if b then (if m₂ then (-1 : ℤ) else 1) else 0) =
      (if b then (if m₃ then (-1 : ℤ) else 1) else 0) +
      (if a then (if m₄ then (-1 : ℤ) else 1) else 0) := by
    linarith
  have final : ∀ a b m₁ m₂ m₃ m₄ : Bool,
      (if a then (if m₁ then (-1 : ℤ) else 1) else 0) +
      (if b then (if m₂ then (-1 : ℤ) else 1) else 0) =
      (if b then (if m₃ then (-1 : ℤ) else 1) else 0) +
      (if a then (if m₄ then (-1 : ℤ) else 1) else 0) →
      OMA.S_arxiv_2102_07529.signAdjustment a m₁ + OMA.S_arxiv_2102_07529.signAdjustment b m₂ +
        OMA.S_arxiv_2102_07529.signAdjustment b m₃ +
        OMA.S_arxiv_2102_07529.signAdjustment a m₄ = 0 := by
    decide
  exact final a b m₁ m₂ m₃ m₄ key
