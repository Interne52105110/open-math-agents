import OMAStatements.S_mo_177671
import Mathlib

/-!
The clause has two inequalities. Unfolding the clause on a valuation gives exactly the CT
condition on the values at 0, 1, 2. Abelian groups are CT trivially. In a product of two
nontrivial groups, (1, h0) with h0 not 1 commutes with every (g, 1), so CT forces G abelian;
symmetrically for H. Conversely products of abelian groups are abelian, hence CT.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177671.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_177671.Clause.SourceHorn, OMA.S_mo_177671.ctClause]
  · intro G _
    have key : ∀ v : ℕ → G,
        ((∃ e ∈ OMA.S_mo_177671.ctClause.equations, OMA.S_mo_177671.Equation.Holds v e) ∨
          (∃ e ∈ OMA.S_mo_177671.ctClause.inequalities, ¬ OMA.S_mo_177671.Equation.Holds v e)) ↔
        ((v 0 = 1 ∨ v 1 * v 2 = v 2 * v 1) ∨
          (¬ v 0 * v 1 = v 1 * v 0 ∨ ¬ v 0 * v 2 = v 2 * v 0)) := by
      intro v
      simp [OMA.S_mo_177671.ctClause, OMA.S_mo_177671.Equation.Holds,
        OMA.S_mo_177671.Term.eval]
    constructor
    · intro h x hx y z hxy hxz
      rcases (key _).mp (h (fun n => if n = 0 then x else if n = 1 then y else z)) with
        (h0 | h0) | (h0 | h0)
      · simp at h0
        exact absurd h0 hx
      · simpa using h0
      · simp at h0
        exact absurd hxy h0
      · simp at h0
        exact absurd hxz h0
    · intro h v
      rw [key]
      by_cases h0 : v 0 = 1
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : v 0 * v 1 = v 1 * v 0
        · by_cases h2 : v 0 * v 2 = v 2 * v 0
          · exact Or.inl (Or.inr (h _ h0 _ _ h1 h2))
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h1)
  · intro G _ hab x _ y z _ _
    exact hab y z
  · intro G H _ _ _ _
    constructor
    · intro hct
      obtain ⟨g0, hg0⟩ := exists_ne (1 : G)
      obtain ⟨h0, hh0⟩ := exists_ne (1 : H)
      constructor
      · intro g g'
        have := hct (1, h0) (by intro e; exact hh0 (congrArg Prod.snd e)) (g, 1) (g', 1)
          (by ext <;> simp) (by ext <;> simp)
        simpa using congrArg Prod.fst this
      · intro g g'
        have := hct (g0, 1) (by intro e; exact hg0 (congrArg Prod.fst e)) (1, g) (1, g')
          (by ext <;> simp) (by ext <;> simp)
        simpa using congrArg Prod.snd this
    · rintro ⟨hG, hH⟩ x _ y z _ _
      ext
      · exact hG _ _
      · exact hH _ _
