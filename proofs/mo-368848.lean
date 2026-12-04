import OMAStatements.S_mo_368848
import Mathlib

/-!
Suppose every model embeds into `M`. By the upward Löwenheim–Skolem theorem the theory, having
an infinite model, has a model `N` of cardinality `max (max ℵ₀ |L|) (2 ^ |M|)`. An injection
`N → M` would give `2 ^ |M| ≤ |M|`, against Cantor's theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368848.main := by
  intro L T hinf
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := FirstOrder.Language.Theory.exists_model_card_eq hinf
    (max (max Cardinal.aleph0 L.card) (2 ^ Cardinal.mk M))
    (le_max_of_le_left (le_max_left _ _)) (by simp)
  obtain ⟨e⟩ := hM N
  have h1 : Cardinal.mk N ≤ Cardinal.mk M := Cardinal.mk_le_of_injective e.injective
  rw [hN] at h1
  exact absurd ((le_max_right _ _).trans h1) (Cardinal.cantor _).not_ge
