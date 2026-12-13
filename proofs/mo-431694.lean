import OMAStatements.S_mo_431694
import Mathlib

/-!
Expand the products entrywise. The entries in positions 10, 32, 20 and 30
recover the four coefficients, and skew symmetry and commutation determine
all remaining entries.
-/

open OMA.S_mo_431694 in
theorem OMA.solution : type_of% @OMA.S_mo_431694.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [← Matrix.ext_iff, Fin.forall_fin_succ, J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]
  · simp [J₁, J₂, J₃]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Jbar₁, Jbar₂, Jbar₃]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [OMA.S_mo_431694.comm, J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]
  · intro w hw
    constructor
    · intro he
      refine ⟨w 1 0 + w 3 2, w 1 0 - w 3 2, 2 * w 2 0, 2 * w 3 0, ?_⟩
      simp only [OMA.S_mo_431694.comm, ← Matrix.ext_iff, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_succ] at hw he ⊢
      simp [Fin.forall_fin_succ, J₁, Jbar₁, Jbar₂, Jbar₃] at hw he ⊢
      grind
    · rintro ⟨p, a, b, c, rfl⟩
      simp only [OMA.S_mo_431694.comm, ← Matrix.ext_iff, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_succ]
      simp [Fin.forall_fin_succ, J₁, Jbar₁, Jbar₂, Jbar₃]
      grind
  · intro p a b c w
    simp only [w, OMA.S_mo_431694.comm, ← Matrix.ext_iff, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_succ]
    simp [Fin.forall_fin_succ, J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]
    grind
