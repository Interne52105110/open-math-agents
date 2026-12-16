import OMAStatements.S_mo_448933
import Mathlib

/-!
Push the density and its normalizing integral through the measurable map.
The observations agree pointwise on the image.
-/

open OMA.S_mo_448933 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 hi ν
  have hm : ν.map T = posterior (μ.map T) L := by
    unfold ν posterior
    rw [Measure.map_smul, lintegral_map hL hT]
    congr 1
    ext s hs
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
      setLIntegral_map hs hL hT]
    rfl
  refine ⟨?_, hm, ?_, ?_⟩
  · unfold ν posterior
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h0 hi
  · intro Y _ F hF
    rw [← hm, Measure.map_map hF hT]
  · intro v hv
    have e : w ∘ observe v t ∘ T = L ∘ T := by
      funext z
      exact congrArg w (funext (hv z))
    rw [e]
