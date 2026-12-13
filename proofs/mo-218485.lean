import OMAStatements.S_mo_218485
import Mathlib

/-!
Identify the dual using dot products. Surjectivity of row multiplication
detects invertibility. Factor the alternating matrix into three triangular
block matrices to compute its determinant without a sign ambiguity.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_218485.main := by
  constructor
  · intro n E phi
    let d := dotProductEquiv ℤ (Fin n)
    have h (x : Fin n → ℤ) : phi x = d (E.vecMul x) := by
      apply LinearMap.ext
      intro y
      exact dotProduct_mulVec x E y
    rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det]
    constructor
    · intro hb
      apply Matrix.vecMul_surjective_iff_isUnit.mp
      intro y
      obtain ⟨x, hx⟩ := hb.2 (d y)
      exact ⟨x, d.injective ((h x).symm.trans hx)⟩
    · intro hu
      have hb : Function.Bijective E.vecMul :=
        ⟨Matrix.vecMul_injective_of_isUnit hu, Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩
      change Function.Bijective (fun x => phi x)
      simp_rw [h]
      exact d.bijective.comp hb
  · intro g J
    have ht : J.transpose = -J := by simp [J, fromBlocks_neg, fromBlocks_transpose]
    refine ⟨ht, ?_, ?_, ?_, ⟨dotProductEquiv ℤ _⟩⟩
    · intro x
      have h : dotProduct x (J.mulVec x) = -dotProduct x (J.mulVec x) := by
        calc
          _ = dotProduct (J.vecMul x) x := dotProduct_mulVec _ _ _
          _ = _ := by rw [← mulVec_transpose, ht, neg_mulVec, neg_dotProduct, dotProduct_comm]
      omega
    · unfold J
      have h : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
        fromBlocks_one.symm
      rw [fromBlocks_multiply, h]
      simp only [fromBlocks_neg, zero_mul, one_mul, neg_mul, neg_zero, add_zero, zero_add]
    · let I : Matrix (Fin g) (Fin g) ℤ := 1
      have h : J = fromBlocks I I 0 I * fromBlocks I 0 (-I) I * fromBlocks I I 0 I := by
        simp [I, J, fromBlocks_multiply]
      rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
      simp [I]
