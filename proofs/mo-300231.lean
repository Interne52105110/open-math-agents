import OMAStatements.S_mo_300231
import Mathlib

/-!
Move with constant nonzero velocity and test whether the state is nonzero.
The test is constant in time at each fixed state. Along the path it skips
the intermediate value one half, even after modification on a null set.
-/

open OMA.S_mo_300231 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_300231.main := by
  classical
  have hp : IsProbabilityMeasure P := by unfold P; infer_instance
  let B : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  let v := B 0
  have hv : v ≠ 0 := B.orthonormal.ne_zero 0
  refine ⟨⟨HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)⟩, hp,
    ⟨fun s _ => (Set.to_countable s).measurableSet⟩, ⟨le_top⟩, 1, one_pos,
    fun _ _ => 0, fun t _ => t • v, fun _ x _ => if x = 0 then 0 else 1,
    fun _ _ => v, fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun _ _ => measurable_const,
      fun _ => continuousOn_const, ?_⟩
    intro s _ t _ _
    constructor
    · simp [P, gaussianReal_zero_var]
    · rw [MeasurableSpace.comap_const]
      unfold P
      exact indep_bot_left _
  · intro t _ ω
    exact ⟨intervalIntegrable_const, by simp [intervalIntegral.integral_const]⟩
  · intro t _ x ω
    exact ⟨intervalIntegrable_const, by simp⟩
  · rintro ⟨Z, hZ, hc⟩
    simp only [P, ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at hZ hc
    have mid : (1 / 2 : ℝ) ∈ Set.Icc (Z 0 PUnit.unit) (Z 1 PUnit.unit) := by
      rw [← hZ 0 (by simp), ← hZ 1 (by simp)]
      norm_num [hv]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc mid
    change Z t PUnit.unit = 1 / 2 at he
    rw [← hZ t ht] at he
    split at he <;> norm_num at he
