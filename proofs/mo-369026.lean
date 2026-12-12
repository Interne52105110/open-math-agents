import OMAStatements.S_mo_369026
import Mathlib

/-!
Successor of `(a, z)` is `(a, z + 1)`, predecessor `(a, z - 1)`. For `u ≤ v`: if the first
coordinates differ, all `(a, z + n)` lie in `[u, v]`, so the interval is infinite; if they agree,
`[u, v]` is the image of the finite integer interval between the second coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L _
  have key : ∀ u v : L ×ₗ ℤ, u ≤ v →
      ((Set.Icc u v).Finite ↔ (ofLex u).1 = (ofLex v).1) := by
    intro u v h
    constructor
    · intro hfin
      by_contra hne
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => toLex ((ofLex u).1, (ofLex u).2 + n)) ?_ ?_ hfin
      · intro m n hmn
        have h3 := congrArg (fun z : L ×ₗ ℤ => (ofLex z).2) hmn
        simpa using h3
      · intro n
        constructor
        · rw [Prod.Lex.le_iff]
          right
          exact ⟨rfl, by show (ofLex u).2 ≤ (ofLex u).2 + n; omega⟩
        · rw [Prod.Lex.le_iff]
          left
          show (ofLex u).1 < (ofLex v).1
          rcases Prod.Lex.le_iff.1 h with h' | ⟨h', _⟩
          · exact h'
          · exact absurd h' hne
    · intro hab
      refine ((Set.finite_Icc (ofLex u).2 (ofLex v).2).image
        (fun z => toLex ((ofLex u).1, z))).subset ?_
      rintro w ⟨h1, h2⟩
      have hc : (ofLex w).1 = (ofLex u).1 := by
        refine le_antisymm ?_ (Prod.Lex.monotone_fst u w h1)
        rw [hab]
        exact Prod.Lex.monotone_fst w v h2
      have hz1 : (ofLex u).2 ≤ (ofLex w).2 := by
        rcases Prod.Lex.le_iff.1 h1 with h | ⟨_, h⟩
        · rw [hc] at h
          exact absurd h (lt_irrefl _)
        · exact h
      have hz2 : (ofLex w).2 ≤ (ofLex v).2 := by
        rcases Prod.Lex.le_iff.1 h2 with h | ⟨_, h⟩
        · rw [hc, hab] at h
          exact absurd h (lt_irrefl _)
        · exact h
      refine ⟨(ofLex w).2, ⟨hz1, hz2⟩, ?_⟩
      rw [← hc]
      rfl
  refine ⟨fun u => ⟨⟨toLex ((ofLex u).1, (ofLex u).2 + 1), ?_, ?_⟩,
    ⟨toLex ((ofLex u).1, (ofLex u).2 - 1), ?_, ?_⟩⟩, ?_⟩
  · rw [Prod.Lex.lt_iff]
    right
    exact ⟨rfl, by show (ofLex u).2 < (ofLex u).2 + 1; omega⟩
  · intro w hw
    rw [Prod.Lex.lt_iff] at hw
    rw [Prod.Lex.le_iff]
    rcases hw with hw | ⟨hw1, hw2⟩
    · left
      exact hw
    · right
      exact ⟨hw1, by show (ofLex u).2 + 1 ≤ (ofLex w).2; omega⟩
  · rw [Prod.Lex.lt_iff]
    right
    exact ⟨rfl, by show (ofLex u).2 - 1 < (ofLex u).2; omega⟩
  · intro w hw
    rw [Prod.Lex.lt_iff] at hw
    rw [Prod.Lex.le_iff]
    rcases hw with hw | ⟨hw1, hw2⟩
    · left
      exact hw
    · right
      exact ⟨hw1, by show (ofLex w).2 ≤ (ofLex u).2 - 1; omega⟩
  · intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact key u v h
    · rw [min_eq_right h, max_eq_left h, eq_comm]
      exact key v u h
