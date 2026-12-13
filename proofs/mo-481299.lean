import OMAStatements.S_mo_481299
import Mathlib

/-!
Accessibility induction rules out infinite descent inside a set.
Conversely each inaccessible point has an inaccessible predecessor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  intro α r s
  constructor
  · intro hs
    rintro ⟨X, hx, hX⟩
    induction hs with
    | intro y _ ih =>
      obtain ⟨z, hz, hr⟩ := hX y hx
      exact ih z hr hz
  · intro h
    by_contra hs
    refine h ⟨{y | ¬ Acc r y}, hs, ?_⟩
    intro y hy
    by_contra hn
    apply hy
    refine Acc.intro y fun z hz => ?_
    by_contra hZ
    exact hn ⟨z, hZ, hz⟩
