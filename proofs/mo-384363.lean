import OMAStatements.S_mo_384363
import Mathlib

/-!
Apply interchange to the two identity elements, then to arrays
with two or three arbitrary entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384363.main := by
  intro M f g e d hf hg h
  have he : e = d := by
    simpa only [(hg e).1, (hg e).2, (hf d).1, (hf d).2, (hf e).1, (hg d).1] using h e d d e
  subst d
  have hop : f = g := by
    funext a b
    simpa only [(hg a).2, (hg b).1, (hf a).2, (hf b).1] using h a e e b
  subst g
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a b
    simpa only [(hf a).1, (hf b).2, (hf b).1, (hf a).2] using h e a b e
  · intro a b c
    simpa only [(hf c).1, (hf a).2] using h a b e c
