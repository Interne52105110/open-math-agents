import OMAStatements.S_mo_203977
import Mathlib

/-!
Pull back along the inverse action by measure-preserving composition.
Composition reverses order, which cancels the reversal from inversion.
-/

open OMA.S_mo_203977 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_203977.main := by
  intro Γ X E _ _ _ _ μ h
  have same {a b : X → X} {ha : MeasurePreserving a μ μ} {hb : MeasurePreserving b μ μ}
      (e : a = b) : Lp.compMeasurePreserving (E := E) (p := 2) a ha =
        Lp.compMeasurePreserving b hb := by subst b; rfl
  refine ⟨fun g => Lp.compMeasurePreserving _ (h g⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g f => Lp.coeFn_compMeasurePreserving f (h g⁻¹)
  · exact fun g f => Lp.norm_compMeasurePreserving f (h g⁻¹)
  · exact fun g => Lp.isometry_compMeasurePreserving (h g⁻¹)
  · intro f
    convert Lp.compMeasurePreserving_id_apply f using 2
    apply same
    funext x
    simp
  · intro g k f
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2
    apply same
    funext x
    simp [mul_smul]
