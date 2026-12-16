import OMAStatements.S_mo_33741
import Mathlib

/-!
Expand the truncated products coefficient by coefficient.
Normalize the resulting integer polynomials and specialize them.
-/

open OMA.S_mo_33741 in
theorem OMA.solution : type_of% @OMA.S_mo_33741.main := by
  have h₁ : ∀ d : ℤ, integrateHT ⟨1, by decide⟩ (thomA1 d) = 3*(d-1)*(d-1) := by
    intro d
    simp [integrateHT, thomA1, classU, critClass, c1TCP2, c2TCP2, chernTCP2, htFromCP2, htT, htAdd, htSub, htNeg, htMul, cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2H, cp2One, cp2Zero]
    ring
  have h₂ : ∀ d : ℤ, integrateHT ⟨2, by decide⟩ (thomA2 d) = 12*(d-1)*(d-2) := by
    intro d
    simp [integrateHT, thomA2, gysinPush, ptMul, ptAdd, ptScale, ptLift, ptX, htZero, htOne, htScale, classU, critClass, c1TCP2, c2TCP2, chernTCP2, htFromCP2, htT, htAdd, htSub, htNeg, htMul, cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2H, cp2One, cp2Zero]
    ring
  have h₃ : ∀ d : ℤ, integrateHT ⟨3, by decide⟩ (thomA3 d) = 50*d*d-192*d+168 := by
    intro d
    simp [integrateHT, thomA3, gysinPush, ptMul, ptAdd, ptScale, ptLift, ptX, htZero, htOne, htScale, classU, critClass, c1TCP2, c2TCP2, chernTCP2, htFromCP2, htT, htAdd, htSub, htNeg, htMul, cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2H, cp2One, cp2Zero]
    ring
  refine ⟨rfl, by decide, ?_, h₁, ?_, h₂, ?_, h₃, ?_⟩
  · intro P Q
    simp [gysinPush, ptMul, ptLift, htZero, htSub, htAdd, htNeg, htMul, cp2Zero,
      cp2Add, cp2Neg, cp2Mul]
  · rw [h₁, h₁, h₁]
    decide
  · norm_num [h₂]
  · norm_num [h₃]
