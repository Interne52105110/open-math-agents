import OMAStatements.S_mo_447080
import Mathlib

/-!
The first column has unit norm. Orthogonality with the second
column and the determinant equation then determine both remaining entries.
The characteristic polynomial and rational identities follow by algebra.
-/

open OMA.S_mo_447080 in
theorem OMA.solution : type_of% @OMA.S_mo_447080.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z w a b
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sp1ToSU2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro A
    constructor
    · rintro ⟨hu, hd⟩
      have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 0) hu
      have k := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 1) hu
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h k
      rw [Matrix.det_fin_two] at hd
      refine ⟨A 0 0, A 1 0, h, ?_⟩
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · change A 0 1 = -starRingEnd ℂ (A 1 0)
        linear_combination A 0 0 * k - starRingEnd ℂ (A 1 0) * hd - A 0 1 * h
      · rfl
      · change A 1 1 = starRingEnd ℂ (A 0 0)
        linear_combination A 1 0 * k + starRingEnd ℂ (A 0 0) * hd - A 1 1 * h
    · rintro ⟨z, w, h, rfl⟩
      constructor
      · apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [sp1ToSU2, Matrix.mul_apply, Fin.sum_univ_two] <;>
          grind
      · simp [Matrix.det_fin_two, sp1ToSU2]
        linear_combination h
  · intro xR _ x y t
    dsimp
    ring
  · intro a b s t h k
    constructor <;> linarith
  · intro a b h k
    constructor <;> linarith
