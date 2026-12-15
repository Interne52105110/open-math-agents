import OMAStatements.S_mo_386220
import Mathlib

/-!
Expand composition componentwise. Testing the two translations separately
forces the coefficients, and their multiples give the converse.
-/

open OMA.S_mo_386220 in
theorem OMA.solution : type_of% @OMA.S_mo_386220.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b t h
    unfold mat2Det at h
    dsimp only [mat2Mul]
    constructor
    · ring
    · linear_combination a.2.2.1 * h
  · intro a b x
    simp only [weierSubst, weierComp, Prod.mk.injEq]
    constructor <;> ring
  · intro a b c
    simp only [weierComp, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intros
    unfold b2Inv a1Trans a2Trans
    ring
  · intro n
    constructor
    · rintro ⟨a, b, h⟩
      refine ⟨a, ?_⟩
      have u := h 0 0 1 0
      have v := h 0 0 0 1
      norm_num [wt2Cobound, a1Trans, a2Trans] at u v
      linarith
    · rintro ⟨a, rfl⟩
      refine ⟨a, 4*a, ?_⟩
      intros
      unfold wt2Cobound a1Trans a2Trans
      ring
  · intros
    unfold a1Trans
    ring
  · intro n
    constructor
    · rintro ⟨a, h⟩
      refine ⟨a, ?_⟩
      have u := h 0 1
      norm_num [wt1Cobound, a1Trans] at u
      linarith
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      intros
      unfold wt1Cobound a1Trans
      ring
