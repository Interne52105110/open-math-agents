import OMAStatements.S_arxiv_2609_02346
import Mathlib

/-!
Apply the unboundedness theorem for primes at the successor of the given bound.
Its weak inequality then gives the strict inequality required here.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  intro n
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, hprime⟩
