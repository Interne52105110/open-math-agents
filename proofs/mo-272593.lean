import OMAStatements.S_mo_272593
import Mathlib

/-!
Each part is elementary: the minors vanish in the quotient by construction, the relations are
linear forms, evaluation of the relations gives the incidence equations, uniqueness statements come
from normalising one coordinate to 1, and `jac` is lower triangular with determinant -(s*q)^3.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  refine ⟨?_, fun R _ x => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b c d
    show Ideal.Quotient.mk OMA.S_mo_272593.minors (X (a, c)) *
        Ideal.Quotient.mk OMA.S_mo_272593.minors (X (b, d)) =
      Ideal.Quotient.mk OMA.S_mo_272593.minors (X (a, d)) *
        Ideal.Quotient.mk OMA.S_mo_272593.minors (X (b, c))
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨a, b, c, d, rfl⟩
  · intro a b c
    show (C (x a c) * X b - C (x b c) * X a).IsHomogeneous 1
    exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  · intro u
    unfold OMA.S_mo_272593.relations
    rw [Ideal.span_le]
    constructor
    · intro h a b c
      have := h ⟨a, b, c, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker] at this
      simp only [OMA.S_mo_272593.rel, map_sub, map_mul, eval_C, eval_X] at this
      exact sub_eq_zero.mp this
    · rintro h _ ⟨a, b, c, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [OMA.S_mo_272593.rel, map_sub, map_mul, eval_C, eval_X]
      exact sub_eq_zero.mpr (h a b c)
  · constructor
    · intro h a b c d
      exact (h c d a b).trans (mul_comm _ _)
    · intro h a b c d
      exact (h c d a b).trans (mul_comm _ _)
  · intro i u hu
    constructor
    · rintro ⟨-, hinc⟩
      refine ⟨fun c => x i c, fun a c => ?_, fun v hv => ?_⟩
      · have h := hinc a i c
        rw [hu, mul_one] at h
        rw [h, mul_comm]
      · funext c
        have h := hv i c
        rw [hu, one_mul] at h
        exact h.symm
    · rintro ⟨v, hv, -⟩
      refine ⟨fun a b c d => ?_, fun a b c => ?_⟩ <;> simp only [hv] <;> ring
  · intro i j hcone hunit
    obtain ⟨y, hy⟩ := hunit
    refine ⟨fun a => x a j * ↑y⁻¹, ⟨?_, fun a b c => ?_⟩, ?_⟩
    · show x i j * ↑y⁻¹ = 1
      rw [← hy, Units.mul_inv]
    · show x a c * (x b j * ↑y⁻¹) = x b c * (x a j * ↑y⁻¹)
      linear_combination (↑y⁻¹ : R) * hcone a b c j
    · rintro u' ⟨hu'1, hu'inc⟩
      funext a
      have h := hu'inc a i j
      rw [hu'1, mul_one] at h
      show u' a = x a j * ↑y⁻¹
      rw [h, ← hy, mul_comm (y : R), mul_assoc, Units.mul_inv, mul_one]
  · intro i j k u hk hinc hunit
    have h := hinc i k j
    rw [hk, mul_one] at h
    rw [h] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  · intro u a b c
    simp
  · intro s q t v hsq
    have htri : (OMA.S_mo_272593.jac s q t v).IsLowerTriangular := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_272593.jac]
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
    show -q * q * q * s * s * s = -1
    linear_combination (-(s * q) ^ 2 - s * q - 1) * hsq
  · intro i j u w hu hw hinc hinc' k l
    have h1 := hinc k i l
    rw [hu, mul_one] at h1
    have h2 : x i l * w j = x i j * w l := hinc' l j i
    rw [hw, mul_one] at h2
    linear_combination h1 + u k * h2
