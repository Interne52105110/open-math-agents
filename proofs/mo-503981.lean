import OMAStatements.S_mo_503981
import Mathlib

/-!
All three parts are entrywise computations on 2 by 2 matrices. For the characterisation,
test the identity on the upper unipotent matrix with t = 1: it forces a * a = a, hence a = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_503981.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro a p
    have h10 := p.property.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_503981.contract, OMA.S_mo_503981.cocharacter, Matrix.mul_apply,
        Fin.sum_univ_two, h10, Matrix.vecMul, dotProduct]
    rw [mul_right_comm, Units.mul_inv, one_mul]
  · intro a
    constructor
    · intro H
      let p0 : OMA.S_mo_503981.Parabolic R :=
        ⟨!![1, 1; 0, 1], by simp, by simp [Matrix.det_fin_two]⟩
      have h := congrArg (fun z => z.1.val 0 1) (H (p0, 1))
      simp [p0, OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.contract] at h
      have h2 : a * a = a := Units.ext (by push_cast; exact h)
      exact mul_left_cancel (h2.trans (mul_one a).symm)
    · rintro rfl q
      apply Prod.ext
      · apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction, OMA.S_mo_503981.contract]
      · simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction]
  · intro a q
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.sourceAction,
          OMA.S_mo_503981.diagonalAction, OMA.S_mo_503981.contract, mul_assoc]
    · simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.sourceAction, OMA.S_mo_503981.diagonalAction]
