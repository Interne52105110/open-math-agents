import OMAStatements.S_mo_219810
import Mathlib

/-!
The statement is false: a Dirac mass cannot be pushed forward onto the restriction of Lebesgue
measure to a domain, since that measure has no atoms. We take `X = Unit` with the Dirac mass,
`E = EuclideanSpace ℝ (Fin 1)` and `Ω` the open unit interval `(0, 1)`, and evaluate both
measures on the singleton `{s ()}`.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (EuclideanSpace ℝ (Fin 1)),
      Ω = WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1) := ⟨_, rfl⟩
  have hconv : Convex ℝ Ω := by
    rw [hΩ]
    exact (convex_pi fun _ _ => convex_Ioo (0 : ℝ) 1).is_linear_preimage
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hne : Ω.Nonempty := ⟨WithLp.toLp 2 (fun _ => 1 / 2), by rw [hΩ]; norm_num⟩
  have hopen : IsOpen Ω := by
    rw [hΩ]
    exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hbdd : Bornology.IsBounded Ω := by
    rw [hΩ]
    exact (PiLp.antilipschitzWith_ofLp 2 _).isBounded_preimage
      (Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo 0 1)
  have hvol : volume Ω = 1 := by
    rw [hΩ, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
    simp
  obtain ⟨s, φ, -, hmp, -, -⟩ := h Unit (Measure.dirac ()) (EuclideanSpace ℝ (Fin 1)) Ω hopen
    (hconv.isConnected hne) hbdd hconv hvol (fun _ => 0) (integrable_zero _ _ _)
  have h1 : (Measure.map s (Measure.dirac ())) {s ()} = 1 := by
    rw [Measure.map_dirac' hmp.measurable ()]
    exact Measure.dirac_apply_of_mem (Set.mem_singleton _)
  have h0 : (volume.restrict Ω) {s ()} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton _).le) (zero_le)
  rw [hmp.map_eq, h0] at h1
  exact zero_ne_one h1
