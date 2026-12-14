import OMAStatements.S_mo_362570
import Mathlib

/-!
For zero coefficients, change the constant solution at initial value x
on the null event W 1 = x. Completeness makes the change adapted.
Every sample then has a spike in the initial value map.
-/

open OMA.S_mo_362570 MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F W complete _ hW allSol
  have null : ∀ x : ℝ, P {ω | W 1 ω = x} = 0 := by
    intro x
    let _ : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [(hW.1.hasLaw_eval 1).measure_eq (p := fun y => y = x) (measurableSet_singleton x)]
    exact measure_singleton x
  let X : ℝ → NNReal → Ω → ℝ := fun x _ ω => if W 1 ω = x then x + 1 else x
  have sol : Solves P F W (fun _ => 0) (fun _ => 0) X := by
    intro x
    refine ⟨?_, Eventually.of_forall (fun _ => continuous_const), fun _ _ => 0,
      fun _ => measurable_const, Eventually.of_forall (fun _ => continuous_const), ?_, ?_⟩
    · intro t
      have hm : MeasurableSet[F t] {ω | W 1 ω = x} :=
        F.mono (show 0 ≤ t from zero_le) _ (complete _ (null x))
      exact Measurable.ite hm measurable_const measurable_const
    · intro t
      have e : (fun n => itoSum W (fun _ _ => 0) t n) = fun _ _ => 0 := by
        funext n ω
        simp [itoSum]
      rw [e]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)
    · have ha : ∀ᵐ ω ∂P, W 1 ω ≠ x := by
        rw [ae_iff]
        simpa using null x
      filter_upwards [ha] with ω hω
      intro t
      simp [X, hω]
  obtain ⟨N, hN, hd⟩ := allSol _ _ X (differentiable_const _) (differentiable_const _)
    ⟨0, LipschitzWith.const _⟩ ⟨0, LipschitzWith.const _⟩ sol
  obtain ⟨ω, hω⟩ := (show ∀ᵐ ω ∂P, ω ∉ N by rw [ae_iff]; simpa using hN).exists
  let a := W 1 ω
  let f : ℝ → ℝ := fun x => X x 0 ω
  have hc : Continuous f := (hd ω hω 0).continuous
  have mid : a + 1/2 ∈ Set.Icc (f (a-1)) (f a) := by
    have ne : W 1 ω ≠ a - 1 := by change a ≠ a - 1; linarith
    change a + 1/2 ∈ Set.Icc (if W 1 ω = a-1 then a-1+1 else a-1)
      (if W 1 ω = a then a+1 else a)
    rw [if_neg ne, if_pos (show W 1 ω = a from rfl)]
    constructor <;> linarith
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (show a-1 ≤ a by linarith) hc.continuousOn mid
  change (if a = y then y+1 else y) = a + 1/2 at he
  split at he <;> linarith [hy.2]
