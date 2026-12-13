import OMAStatements.S_mo_492844
import Mathlib

/-!
Well-founded induction fixes every predecessor, using surjectivity for the reverse inclusion.
Equality on Bool is extensional and has a nontrivial symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  constructor
  · intro M r hw he f hf x
    induction x using hw.induction with
    | h x ih =>
      apply he
      intro z
      constructor
      · intro hz
        obtain ⟨y, rfl⟩ := f.surjective z
        have hy := (hf y x).mp hz
        rwa [ih y hy]
      · intro hz
        have hz' := (hf z x).mpr hz
        rwa [ih z hz] at hz'
  · refine ⟨Bool, Eq, fun x y h => (h x).mp rfl, ?_, Equiv.swap true false,
      fun x y => (Equiv.swap true false).injective.eq_iff, true, by simp⟩
    intro h
    exact h.irrefl.irrefl true rfl
