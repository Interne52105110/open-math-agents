import OMAStatements.S_mo_184826
import Mathlib

/-!
Expand the invariant equations and factor their difference.
The two outputs of multiplication have the same second component under the hypotheses.
-/

open OMA.S_mo_184826 in
theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    simp only [rel, invariants, Prod.mk.injEq, mul_sub, sub_eq_zero]
    grind
  · intro R _ x z
    constructor
    · rintro ⟨⟨a,b⟩, h⟩
      change (a,a*b) = (x,z) at h
      cases h
      exact ⟨b, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x,y), rfl⟩
  · intro k _ _
    dsimp only
    refine ⟨by simp [mul2], by simp [mul2], ?_⟩
    rintro ⟨⟨a,b,c⟩, ⟨d,e,f⟩, h, g, u, v⟩
    simp [OMA.S_mo_184826.first, second, mul3] at h g u v
    obtain ⟨rfl, rfl⟩ := h
    simp_all
