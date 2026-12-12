import OMAStatements.S_mo_339510
import Mathlib

/-!
The function f is invariant under the ergodic time-1 map, hence a.e. constant by
`Ergodic.ae_eq_const_of_ae_eq_comp_ae`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_339510.main := by
  intro X _ μ φ f herg hf hinv
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hinv 1 x)
  exact ⟨c, hc⟩
