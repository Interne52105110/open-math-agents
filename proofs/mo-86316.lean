import OMAStatements.S_mo_86316
import Mathlib

/-!
If a post-state expression represents the pre-state expression, the latter factors through the
transition. Conversely, if the pre-state value only depends on the post-state, define an
observable of the post-state by choosing a preimage (and a default value outside the image of
the transition); by completeness it is denoted by a post-state expression.
-/

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_86316.main := by
  intro α β γ P Q preEval postEval _ complete T p
  constructor
  · rintro ⟨q, hq⟩ x y hxy
    rw [← hq x, ← hq y, hxy]
  · intro h
    obtain ⟨q, hq⟩ :=
      complete (fun b => if hb : ∃ s, T s = b then preEval p hb.choose else default)
    refine ⟨q, fun s => ?_⟩
    rw [hq, dif_pos (⟨s, rfl⟩ : ∃ s', T s' = T s)]
    exact h _ _ (Exists.choose_spec (⟨s, rfl⟩ : ∃ s', T s' = T s))
