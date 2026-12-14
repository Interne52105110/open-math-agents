import OMAStatements.S_mo_172502
import Mathlib

/-!
Homogeneity follows from the degrees of the three monomials.
Frobenius is additive and its derivative vanishes. At infinity a rational
point would give a forbidden p-th root after changing sign.
-/

open OMA.S_mo_172502 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172502.main := by
  intro p hp h k _ _ a ha
  have hp0 : p ≠ 0 := by omega
  have hp1 : p - 1 ≠ 0 := by omega
  have hp2 : p - 1 - 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rosenlichtProj
    apply IsHomogeneous.add
    · apply IsHomogeneous.sub
      · exact isHomogeneous_X_pow _ _
      · have he : 1 + (p - 1) = p := by omega
        have hm := (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X_pow 2 (p - 1))
        rw [he] at hm
        exact hm
    · exact isHomogeneous_C_mul_X_pow _ _ _
  · intro K _ _
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨?_, ?_, ?_⟩
    · simp [rosenlichtAffine, zero_pow hp0]
    · intro u v hu hv
      simp only [rosenlichtAffine, map_add, map_sub, map_mul, map_pow, eval_X, eval_C,
        Pi.add_apply, add_pow_char] at hu hv ⊢
      linear_combination hu + hv
    · intro u
      simp [rosenlichtAffine]
  · intro y hy
    simp [rosenlichtInfChart, zero_pow hp1] at hy
    apply ha (-y)
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
    linear_combination -hy
  · intro K _ _ α hα
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    constructor
    · simpa [rosenlichtInfChart, zero_pow hp1] using hα
    · simp [rosenlichtInfChart, zero_pow hp2]
