import OMAStatements.S_mo_338026
import Mathlib

/-!
The statement is false: nothing constrains `R` outside `U`. On `Bool` with `U = {true}`,
`V = {false}`, take `R` constant equal to `ℚ` placed in degree `0`. Then the homology in the
promised degree must be `ℚ` at `true` and zero at `false`, making `ℚ` a zero module.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  intro h
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let K : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj Q
  have hfin : ∀ (_ : Bool) (i : ℤ), FiniteDimensional ℚ (K.X i) := by
    intro _ i
    by_cases hi : i = 0
    · subst hi
      have : Module.Finite ℚ Q := Module.Finite.self ℚ
      exact Module.Finite.equiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).symm.toLinearEquiv
    · have : Subsingleton (K.X i) :=
        ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ i hi)
      infer_instance
  obtain ⟨i, hU, hout⟩ := h Bool {true} {false} (isOpen_discrete _).isLocallyClosed
    (isOpen_discrete _).isLocallyClosed (by ext b; cases b <;> simp) (by
      intro hs
      have hm := hs (Set.mem_singleton true)
      rw [closure_discrete] at hm
      simp at hm) (fun _ => K) (fun _ => Q) hfin
    ⟨0, 0, fun _ i hi => HomologicalComplex.isZero_single_obj_X _ _ _ i (by omega)⟩
    (fun _ => ⟨Iso.refl _⟩)
  have hz : IsZero (K.homology i) := hout false (by simp)
  obtain ⟨e⟩ := hU ⟨true, rfl⟩
  have hQ : IsZero Q := hz.of_iso e.symm
  have hs : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hQ
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
