import OMAStatements.S_mo_297388
import Mathlib

/-!
Split a vector into half its sum and half its difference with its image.
The bracket respects the products of eigenvalue signs.
-/

open OMA.S_mo_297388 in
theorem OMA.solution : type_of% @OMA.S_mo_297388.main := by
  intro L _ _ θ h
  refine ⟨?_, by simp [inCartanDual], ?_, ?_, ?_⟩
  · intro x
    refine ⟨(⟨(2 : ℝ)⁻¹ • (x + θ x), ?_⟩, ⟨(2 : ℝ)⁻¹ • (x - θ x), ?_⟩), ?_, ?_⟩
    · rw [map_smul, map_add, h, add_comm]
    · rw [map_smul, map_sub, h, ← smul_neg, neg_sub]
    · change x = (2 : ℝ)⁻¹ • (x + θ x) + (2 : ℝ)⁻¹ • (x - θ x)
      module
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ he
      change x = a + b at he
      apply Prod.ext <;> apply Subtype.ext
      · change a = (2 : ℝ)⁻¹ • (x + θ x)
        rw [he, map_add, ha, hb]
        module
      · change b = (2 : ℝ)⁻¹ • (x - θ x)
        rw [he, map_add, ha, hb]
        module
  · rintro u v ⟨a,b⟩ ⟨c,d⟩
    simp [inCartanDual, a, b, c, d]
    exact add_comm _ _
  · rintro c u ⟨a,b⟩
    simp [inCartanDual, a, b]
  · rintro u v ⟨a,b⟩ ⟨c,d⟩
    simp only [inCartanDual, complexBracket, map_sub, map_add, θ.map_lie, a, b, c, d,
      neg_lie, lie_neg, neg_neg]
    exact ⟨trivial, by abel⟩
