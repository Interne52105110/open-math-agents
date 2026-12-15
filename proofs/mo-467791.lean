import OMAStatements.S_mo_467791
import Mathlib

/-!
Restrict complex conjugation to the algebraic numbers and transport it
to the given closure. Its action on the imaginary unit detects nontriviality.
-/

open Complex ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_467791.main := by
  have : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  have aux (K : Type) [Field K] : IsAlgClosure K (AlgebraicClosure K) := inferInstance
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := aux ℚ
  let e := IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)
  let c := (Complex.conjAe.restrictScalars ℚ).algebraicClosure
  let σ := (e.trans c).trans e.symm
  have act (x : AlgebraicClosure ℚ) : (e (σ x) : ℂ) = conj (e x : ℂ) := by
    change (e (e.symm (c (e x))) : ℂ) = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨σ, ?_, ?_⟩
  · intro h
    let i : algebraicClosure ℚ ℂ := ⟨I, mem_algebraicClosure_iff'.2 isIntegral_rat_I⟩
    have hi := act (e.symm i)
    rw [h] at hi
    change (e (e.symm i) : ℂ) = conj (e (e.symm i) : ℂ) at hi
    rw [e.apply_symm_apply] at hi
    change I = conj I at hi
    have him := congrArg Complex.im hi
    norm_num at him
  · apply AlgEquiv.ext
    intro x
    apply e.injective
    apply Subtype.ext
    change (e (σ (σ x)) : ℂ) = (e x : ℂ)
    rw [act, act, conj_conj]
