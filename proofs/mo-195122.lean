import OMAStatements.S_mo_195122
import Mathlib

/-!
Apply the product rule twice to the real power times the solution.
Rewrite shifted powers using division by the positive variable.
-/

open OMA.S_mo_195122 in
theorem OMA.solution : type_of% @OMA.S_mo_195122.main := by
  constructor
  · intro a c u v w hu hv
    let p := 1 - c
    refine ⟨fun z => p * z ^ (p - 1) * u z + z ^ p * v z,
      fun z => (p * ((p - 1) * z ^ (p - 1 - 1)) * u z + p * z ^ (p - 1) * v z) +
        (p * z ^ (p - 1) * v z + z ^ p * w z), ?_, ?_, ?_⟩
    · intro z hz
      exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).mul (hu z hz)
    · intro z hz
      have h := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hz.ne')
      have h' := Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')
      exact ((h.const_mul p).mul (hu z hz)).add (h'.mul (hv z hz))
    · intro z hz
      dsimp only
      rw [Real.rpow_sub_one hz.ne' (p - 1), Real.rpow_sub_one hz.ne' p]
      unfold p
      field_simp
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [paramMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]
