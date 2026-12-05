import OMAStatements.S_mo_343379
import Mathlib

/-!
Fibers of size at most one means injective, and an injective self-map of a finite type is
bijective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    have hinj : Function.Injective f := by
      intro a b hab
      have h2 := Finset.card_le_one.1 (h (f a))
      exact h2 a (by simp) b (by simp [hab])
    exact Finite.injective_iff_bijective.1 hinj
  · intro hf y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hf.1 (ha.trans hb.symm)
