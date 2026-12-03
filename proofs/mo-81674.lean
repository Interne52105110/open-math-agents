import OMAStatements.S_mo_81674
import Mathlib

/-!
Every position is decided: by induction on the number of remaining squares, either the player to
move has a square and a legal next line leading to a position won against the opponent, or every
such choice leads to a position won by the next mover, which is exactly a certificate for the
opponent. Applying this to the full grid gives the alternative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81674.main := by
  intro n grid
  have D : ∀ (k : ℕ) (remaining : Finset (OMA.S_mo_81674.Square n))
      (prior : OMA.S_mo_81674.Line), remaining.card = k →
      OMA.S_mo_81674.Forces true remaining prior ∨
        OMA.S_mo_81674.Forces false remaining prior := by
    intro k
    induction k with
    | zero =>
      intro remaining prior hk
      right
      apply OMA.S_mo_81674.Forces.reply
      intro s hs
      rw [Finset.card_eq_zero] at hk
      rw [hk] at hs
      simp at hs
    | succ k ih =>
      intro remaining prior hk
      by_cases h : ∃ s ∈ remaining, OMA.S_mo_81674.Cuts prior s ∧
          ∃ next, OMA.S_mo_81674.Legal next (remaining.erase s) ∧
            OMA.S_mo_81674.Forces false (remaining.erase s) next
      · obtain ⟨s, hs, hc, next, hl, hf⟩ := h
        exact Or.inl (OMA.S_mo_81674.Forces.move hs hc hl hf)
      · right
        apply OMA.S_mo_81674.Forces.reply
        intro s hs hc next hl
        have hcard : (remaining.erase s).card = k := by
          have h1 := Finset.card_erase_of_mem hs
          omega
        rcases ih (remaining.erase s) next hcard with h1 | h1
        · exact h1
        · exact absurd ⟨s, hs, hc, next, hl, h1⟩ h
  by_cases h : ∃ first : OMA.S_mo_81674.Line,
      OMA.S_mo_81674.Legal first grid ∧ OMA.S_mo_81674.Forces false grid first
  · exact Or.inl h
  · right
    intro first hl
    rcases D _ grid first rfl with h1 | h1
    · exact h1
    · exact absurd ⟨first, hl, h1⟩ h
