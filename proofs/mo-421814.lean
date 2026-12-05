import OMAStatements.S_mo_421814
import Mathlib

/-!
Take w = 0. The pushforward under the constant map x ↦ inner x 0 = 0 is the Dirac mass at 0,
which gives mass 1 to the singleton {0}, while any measure with a density with respect to
Lebesgue measure gives mass 0 to a singleton.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_421814.main := by
  intro n f _ _ hprob ⟨g, hg⟩
  have hc : (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x (0 : EuclideanSpace ℝ (Fin n)))
      = fun _ => (0 : ℝ) := funext fun x => inner_zero_right x
  have h := congrArg (fun m : Measure ℝ => m {0}) (hg 0)
  simp only [hc] at h
  rw [Measure.map_apply measurable_const (measurableSet_singleton 0),
    Set.preimage_const_of_mem (Set.mem_singleton 0), measure_univ,
    withDensity_apply _ (measurableSet_singleton 0),
    setLIntegral_measure_zero _ _ Real.volume_singleton] at h
  exact one_ne_zero h
