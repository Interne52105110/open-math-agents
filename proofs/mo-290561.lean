import OMAStatements.S_mo_290561
import Mathlib

/-!
Expand each component and reduce the polynomial identities with the two
relations for the inverses of two and three.
-/

open OMA.S_mo_290561 in
theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    simp only [chernChar, whitneySum, chowAdd, ChowClass.mk.injEq]
    exact ⟨trivial, trivial, by ring, by ring⟩
  · rintro R _ C ⟨r,x,y,z⟩
    simp only [chernFromChar, chernChar, BundleChern.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · linear_combination y * C.two_mul_inv2
    · linear_combination C.inv2 * (x^3 - 2*x*y + 2*z) * C.three_mul_inv3 +
        z * C.two_mul_inv2
  · rintro R _ C ⟨r,x,y,z⟩
    simp only [chernChar, chernFromChar, ChowClass.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · linear_combination C.inv2 * (-x^2) * C.two_mul_inv2 + y * C.two_mul_inv2
    · linear_combination (z - C.inv2*C.inv3*x^3) * C.two_mul_inv2 +
        (C.inv2^2*C.inv3*x^3 + 2*C.inv2*z) * C.three_mul_inv3
  · intro R _ C x y
    simp only [chernChar, lineBundle, chowMul, ChowClass.mk.injEq]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination x*y * C.two_mul_inv2
    · linear_combination C.inv2*x*y*(x+y) * C.three_mul_inv3
  · rintro R _ C ⟨r,x,y,z⟩
    dsimp only [chernChar]
    refine ⟨fun h => ⟨h, rfl⟩, ?_, ?_⟩
    · rintro hr rfl
      refine ⟨hr, rfl, ?_⟩
      linear_combination -y * C.two_mul_inv2
    · rintro hr rfl rfl
      refine ⟨hr, rfl, by ring, ?_⟩
      linear_combination z * C.two_mul_inv2 + 2*C.inv2*z * C.three_mul_inv3
