import OMAStatements.S_mo_446855
import Mathlib

/-!
Reduce entries modulo N. If the lower left block vanishes, multiplication
on the right by the inverse gives the lower right block a right inverse.
For square matrices over a commutative ring this is also a left inverse,
so the inverse has zero lower left block as well.
-/

open OMA.S_mo_446855 in
theorem OMA.solution : type_of% @OMA.S_mo_446855.main := by
  intro k N
  let I := Fin k ⊕ Fin k
  let r : Matrix I I ℤ →+* Matrix I I (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
  have crit (M : Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ) :
      IsBlockCongruence N M ↔ (r M.val).toBlocks₂₁ = 0 := by
    constructor
    · intro h
      ext i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h i j)
    · intro h i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (congrFun (congrFun h i) j)
  have lower (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N))
      (h : A.toBlocks₂₁ = 0) :
      (A * B).toBlocks₂₁ = A.toBlocks₂₂ * B.toBlocks₂₁ ∧
      (A * B).toBlocks₂₂ = A.toBlocks₂₂ * B.toBlocks₂₂ := by
    have e := Matrix.fromBlocks_multiply A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
      B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
    rw [Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks, h, zero_mul, zero_mul,
      zero_add, zero_add] at e
    rw [e]
    exact ⟨rfl, rfl⟩
  have oneBlocks : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N)).toBlocks₂₁ = 0 ∧
      (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N)).toBlocks₂₂ = 1 := by
    rw [← Matrix.fromBlocks_one]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply (crit 1).mpr
    change (r 1).toBlocks₂₁ = 0
    rw [map_one]
    exact oneBlocks.1
  · intro A B ha hb
    apply (crit _).mpr
    change (r (A.val * B.val)).toBlocks₂₁ = 0
    rw [map_mul, (lower _ _ ((crit A).mp ha)).1, (crit B).mp hb, mul_zero]
  · intro A ha
    apply (crit _).mpr
    have e : r A.val * r (A⁻¹).val = 1 := by
      rw [← map_mul]
      change r (A * A⁻¹).val = 1
      rw [mul_inv_cancel]
      exact map_one r
    obtain ⟨hc, hd⟩ := lower _ (r (A⁻¹).val) ((crit A).mp ha)
    rw [e, oneBlocks.1] at hc
    rw [e, oneBlocks.2] at hd
    have hl := mul_eq_one_comm.mp hd.symm
    rw [← one_mul (r (A⁻¹).val).toBlocks₂₁, ← hl, mul_assoc, ← hc, mul_zero]
