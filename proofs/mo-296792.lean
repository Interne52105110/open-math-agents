import OMAStatements.S_mo_296792
import Mathlib

/-!
Evaluation detects quasi-isomorphisms. Cancel the comparison on the right
and use preservation by exact sheafification.
-/

open OMA.S_mo_296792 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol e ha hh hr
  have hhol : QuasiIso hol := (HomologicalComplex.quasiIso_iff_evaluation hol).mpr hh
  have hres : QuasiIso res := (HomologicalComplex.quasiIso_iff_evaluation res).mpr hr
  have hinc : QuasiIso inc := by
    rw [← quasiIso_iff_comp_right inc hol, e]
    exact (HomologicalComplex.quasiIso_iff_evaluation alg).mpr ha
  infer_instance
