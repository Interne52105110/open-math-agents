import OMAStatements.S_mo_180750
import Mathlib

/-!
Represent the functional by an inner product and apply Parseval in both bases.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis u.toBasis
  let _ : CompleteSpace V := FiniteDimensional.complete ℂ V
  let x := (InnerProductSpace.toDual ℂ V).symm φ.toContinuousLinearMap
  have hx (v : V) : φ v = inner ℂ x v :=
    (InnerProductSpace.toDual_symm_apply (y := φ.toContinuousLinearMap) (x := v)).symm
  simp_rw [hx]
  exact (u.sum_sq_norm_inner_left x).trans (w.sum_sq_norm_inner_left x).symm
