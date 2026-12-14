import OMAStatements.S_mo_476917
import Mathlib

/-!
Expand the cocycle laws and factor a triangular element into a shear and a diagonal.
The bracket, Jacobi and product identities follow by polynomial normalization.
-/

open OMA.S_mo_476917 in
theorem OMA.solution : type_of% @OMA.S_mo_476917.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G W _ _ R r g h
    simp only [sklyaninCoboundary, sub_eq_add_neg, R.ad_mul, R.ad_add, R.ad_neg]
    abel
  · intro G W _ _ R c hc
    have e := hc 1 1
    rw [one_mul, R.ad_one] at e
    have hz : c 1 = 0 := by exact add_left_cancel (show c 1 + c 1 = c 1 + 0 by rw [← e, add_zero])
    refine ⟨hz, fun g => eq_neg_of_add_eq_zero_left ?_⟩
    rw [← hc, inv_mul_cancel, hz]
  · intro K _ u v w
    simp [bBracket, bDelta, bAdLie, bWedge]
    exact ⟨by ring, by ring, by ring⟩
  · rintro K _ _ ⟨r, hr⟩
    simpa [bDelta, bAdLie] using hr (0, 1)
  · intro K _ g h j u v w
    have hg := g.ha
    have hh := h.ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [bMul]
      constructor <;> ring
    · simp [bMul, bOne]
    · simp [bMul, bOne]
    · simp [bMul, bInv, bOne, hg]
    · simp [bMul, bInv, bOne, hg]
    · simp [bAd, bBracket]
      ring
    · simp only [bWedge, bAd, bAdWedge]
      ring
    · simp only [bMul, bAdWedge]
      ring
    · simp only [bCocycle, bMul, bAdWedge]
      field_simp
      ring
  · intro K _ φ hc hd hu g
    have e := hc ⟨1, g.a * g.b, one_ne_zero⟩ ⟨g.a, 0, g.ha⟩
    rw [hd, hu] at e
    simpa [bMul, bAdWedge, bCocycle, ← mul_assoc, g.ha] using e
  · intro K _ a b f g h s t
    simp only [poissonB, poissonJet1]
    exact ⟨by ring, by ring, by ring⟩
  · intro K _ g h f j
    simp only [poissonProd, poissonB, bMul]
    ring
  · intro K _ a b
    simp [poissonB]
