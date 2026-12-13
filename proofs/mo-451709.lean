import OMAStatements.S_mo_451709
import Mathlib

/-!
Compare the least proof indices. Equality is excluded by consistency
at a single index, and involutivity reverses the comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451709.main := by
  classical
  intro S P neg hn
  refine ⟨?_, ?_, ?_⟩
  · rintro s ⟨⟨x, hx, h⟩, y, hy, k⟩
    rw [hn] at k
    exact (h y hy).not_ge (k x hx).le
  · intro ex disj s
    rcases lt_or_ge (Nat.find (ex s)) (Nat.find (ex (neg s))) with h | h
    · exact Or.inl ⟨_, Nat.find_spec (ex s), fun _ hy =>
        h.trans_le (Nat.find_min' (ex (neg s)) hy)⟩
    · right
      refine ⟨_, Nat.find_spec (ex (neg s)), ?_⟩
      rw [hn]
      intro y hy
      exact lt_of_le_of_ne (h.trans (Nat.find_min' (ex s) hy)) (by
        intro he
        subst y
        exact disj _ s ⟨hy, Nat.find_spec (ex (neg s))⟩)
  · rintro s c ⟨x, hx, hp⟩ h
    exact ⟨x, hp, fun y hy => hx.trans_le (h y hy)⟩
