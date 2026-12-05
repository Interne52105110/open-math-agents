import OMAStatements.S_mo_316726
import Mathlib

/-!
Part 1: with v = u ≠ 0, the relation u l = m u cancels to l = m; conversely u = v = 1 works.
Part 2: v = u and u² = u give u (u - 1) = 0, so u = v = 0 or u = v = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, hu, -, rfl, h⟩
    exact mul_left_cancel₀ hu (h.trans (mul_comm m v))
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v hvu _ hu _
    subst hvu
    have h0 : v * (v - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl ⟨h, h⟩
    · have h1 : v = 1 := sub_eq_zero.1 h
      exact Or.inr ⟨h1, h1⟩
