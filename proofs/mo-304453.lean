import OMAStatements.S_mo_304453
import Mathlib

/-!
(a) For `a ≪ b` sigma-finite, a bound `rnDeriv a b ≤ C` a.e. gives
`a = b.withDensity (rnDeriv a b) ≤ b.withDensity C = C • b`; conversely `a ≤ C • b` gives
`∫⁻ x in s, rnDeriv a b ∂b ≤ a s ≤ ∫⁻ x in s, C ∂b` for all measurable `s`, hence the a.e. bound.
(b) Domination is transitive and pushes forward along measurable maps, so by (a) both sides of
the second equivalence reduce to domination, which transfers along the comparisons given.
-/

open MeasureTheory ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' h1 h2 h3 h4
  have A : ∀ (a b : Measure Y) [SigmaFinite a] [SigmaFinite b], a ≪ b →
      (OMA.S_mo_304453.BoundedDerivative a b ↔ OMA.S_mo_304453.Dominated a b) := by
    intro a b _ _ hab
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C, ?_⟩
      calc a = b.withDensity (a.rnDeriv b) := (Measure.withDensity_rnDeriv_eq a b hab).symm
        _ ≤ b.withDensity (fun _ => (C : ℝ≥0∞)) := withDensity_mono hC
        _ = (C : ℝ≥0∞) • b := withDensity_const _
    · rintro ⟨C, hC⟩
      refine ⟨C, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv a b)
        fun s _ _ => ?_⟩
      calc ∫⁻ x in s, a.rnDeriv b x ∂b ≤ a s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ ((C : ℝ≥0∞) • b) s := hC s
        _ = (C : ℝ≥0∞) * b s := by rw [Measure.smul_apply, smul_eq_mul]
        _ = ∫⁻ _ in s, (C : ℝ≥0∞) ∂b := (setLIntegral_const s _).symm
  have trans : ∀ a b c : Measure Y, OMA.S_mo_304453.Dominated a b →
      OMA.S_mo_304453.Dominated b c → OMA.S_mo_304453.Dominated a c := by
    rintro a b c ⟨C1, e1⟩ ⟨C2, e2⟩
    refine ⟨C1 * C2, Measure.le_iff'.2 fun s => ?_⟩
    have k1 : a s ≤ C1 * b s := (e1 s).trans_eq (by rw [Measure.smul_apply, smul_eq_mul])
    have k2 : b s ≤ C2 * c s := (e2 s).trans_eq (by rw [Measure.smul_apply, smul_eq_mul])
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    exact k1.trans (by gcongr)
  have mapD : ∀ a b : Measure X, OMA.S_mo_304453.Dominated a b →
      OMA.S_mo_304453.Dominated (a.map f) (b.map f) := by
    rintro a b ⟨C, h⟩
    exact ⟨C, (Measure.map_mono h hf).trans_eq (Measure.map_smul _ _ _)⟩
  refine ⟨A ν (μ.map f) hν, ?_⟩
  rw [A ν (μ.map f) hν, A ν' (μ'.map f) hν']
  constructor
  · intro h
    exact trans _ _ _ h4 (trans _ _ _ h (mapD _ _ h1))
  · intro h
    exact trans _ _ _ h3 (trans _ _ _ h (mapD _ _ h2))
