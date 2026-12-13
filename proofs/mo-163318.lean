import OMAStatements.S_mo_163318
import Mathlib

/-!
A separating normal subgroup is proper, hence trivial under simplicity.
Its finite quotient would then be equivalent to the infinite group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ _ h hs
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hn, hf, hgN⟩ := h g hg
  rcases hn.eq_bot_or_eq_top with he | he
  · subst N
    have : Finite G := Finite.of_surjective _ (QuotientGroup.quotientBot (G := G)).surjective
    exact (Set.infinite_univ (α := G)) (Set.toFinite _)
  · exact hgN (by simp [he])
