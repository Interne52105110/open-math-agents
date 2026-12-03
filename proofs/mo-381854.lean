import OMAStatements.S_mo_381854
import Mathlib

/-!
The statement is false. Take n = 1, Ω = ℝ with the standard Gaussian law (no atoms) and
X t ω = 1 if t 0 = ω, else 0. Each X t is a.e. zero, so X is a modification of the zero process,
hence Gaussian, and the zero process is a continuous modification. But no path t ↦ X t ω is
continuous (it takes only the values 0 and 1 and both occur on a line), so the left side fails.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let X : (Fin 1 → ℝ) → ℝ → ℝ := fun t ω => if t 0 = ω then 1 else 0
  have hXm : ∀ t, Measurable (X t) := fun t =>
    Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
      measurable_const
  have hXae : ∀ t, X t =ᵐ[gaussianReal 0 1] (fun _ => (0 : ℝ)) := by
    intro t
    have hne : ∀ᵐ ω ∂(gaussianReal 0 1), ω ≠ t 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (t 0)
    filter_upwards [hne] with ω hω
    simp only [X, if_neg (Ne.symm hω)]
  have hZ : IsGaussianProcess (fun (_ : Fin 1 → ℝ) (_ : ℝ) => (0 : ℝ)) (gaussianReal 0 1) :=
    ⟨fun I => ⟨by
      show IsGaussian ((gaussianReal 0 1).map (fun _ => I.restrict (fun _ => (0 : ℝ))))
      rw [Measure.map_const, measure_univ, one_smul]
      infer_instance⟩⟩
  have hGP : IsGaussianProcess X (gaussianReal 0 1) := hZ.congr (fun t => (hXae t).symm)
  have H := (h 1 ℝ (gaussianReal 0 1) X hXm hGP).mpr
    ⟨fun _ _ => 0, fun _ => measurable_const, hXae, ae_of_all _ (fun _ => continuous_const)⟩
  obtain ⟨ω, hω⟩ := H.exists
  have hg : Continuous (fun s : ℝ => X (fun _ => ω + s) ω) :=
    hω.comp (continuous_pi fun _ => continuous_const.add continuous_id)
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (X (fun _ => ω + 1) ω) (X (fun _ => ω + 0) ω) := by
    simp only [X]
    rw [if_neg (by intro h1; linarith), if_pos (add_zero ω)]
    constructor <;> norm_num
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hg.continuousOn hmem
  simp only [X] at hs
  split_ifs at hs <;> norm_num at hs
