import OMAStatements.S_mo_79100
import Mathlib

/-!
Multiplication and multiplication after conjugating the second factor send I tensor I
to opposite signs. This gives complementary nonunits.
-/

theorem OMA.solution : type_of% @OMA.S_mo_79100.main := by
  intro h
  let t := TensorProduct.tmul ℝ Complex.I Complex.I
  let a := TensorProduct.tmul ℝ (1 / 2 : ℂ) (1 : ℂ) * (1 + t)
  let F : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => mul_comm _ _)
  let G : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom (fun _ _ => mul_comm _ _)
  have hf : F t = -1 := Complex.I_mul_I
  have hg : G t = 1 := by
    change Complex.I * starRingEnd ℂ Complex.I = 1
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · apply (hu.map F).ne_zero
    unfold a
    rw [map_mul, map_add, map_one, hf, add_neg_cancel, mul_zero]
  · apply (hu.map G).ne_zero
    unfold a
    rw [map_sub, map_one, map_mul, map_add, map_one, hg]
    have hhalf : G (TensorProduct.tmul ℝ (1 / 2 : ℂ) (1 : ℂ)) = 1 / 2 := by
      change 1 / 2 * starRingEnd ℂ 1 = (1 / 2 : ℂ)
      rw [map_one, mul_one]
    rw [hhalf]
    norm_num
