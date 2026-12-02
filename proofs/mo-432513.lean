import OMAStatements.S_mo_432513
import Mathlib

/-!
The event that the pointwise minimum stays above b on the given times is the intersection over
the copies of the preimages of one measurable set T of paths. Independence turns the measure of
the intersection into the product, and the common law makes all the factors equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hmeas hlaw times b
  obtain ⟨T, hT⟩ : ∃ T : Set (ℕ → ℝ), T = ⋂ t ∈ times, {f : ℕ → ℝ | b t < f t} := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hT]
    exact Finset.measurableSet_biInter times fun t _ =>
      measurableSet_lt measurable_const (measurable_pi_apply t)
  have hTmem : ∀ f : ℕ → ℝ, f ∈ T ↔ ∀ t ∈ times, b t < f t := by
    intro f
    rw [hT]
    exact Set.mem_iInter₂
  have h1 : μ (⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))), X i ⁻¹' T)
      = ∏ i ∈ (Finset.univ : Finset (Fin (M + 1))), μ (X i ⁻¹' T) :=
    ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind Finset.univ
      (fun _ _ => hTm)
  have h2 : ∀ i : Fin (M + 1), μ (X i ⁻¹' T) = μ (X 0 ⁻¹' T) := by
    intro i
    rw [← MeasureTheory.Measure.map_apply (μ := μ) (hmeas i) hTm,
      ← MeasureTheory.Measure.map_apply (μ := μ) (hmeas 0) hTm, hlaw i]
  have h3 : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t))}
      = ⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))), X i ⁻¹' T := by
    ext ω
    rw [Set.mem_iInter₂]
    constructor
    · intro h i _
      exact (hTmem (X i ω)).mpr fun t ht =>
        (Finset.lt_inf'_iff _).mp (h t ht) i (Finset.mem_univ i)
    · intro h
      show ∀ t ∈ times, b t < Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (M + 1) => X i ω t)
      intro t ht
      exact (Finset.lt_inf'_iff _).mpr fun i hi => (hTmem (X i ω)).mp (h i hi) t ht
  have h4 : {ω | ∀ t ∈ times, b t < X 0 ω t} = X 0 ⁻¹' T := by
    ext ω
    exact (hTmem (X 0 ω)).symm
  rw [h3, h4, h1, Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
