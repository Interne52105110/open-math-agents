import OMAStatements.S_mo_331926
import Mathlib

/-!
The constant functions 0 and 1 have the same modulus (the oscillation |f y - f x| is 0 for both).
The zero function is in global BV, so its modulus lies in V, hence the constant 1 would be in global
BV, in particular integrable on (Fin n → ℝ). But for n > 0 the volume of the whole space is
⊤ ^ n = ⊤, so the measure is not finite and the constant 1 is not integrable.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn ⟨V, hV⟩
  have hmod : OMA.S_mo_331926.modulus (fun _ : OMA.S_mo_331926.Space n => (1 : ℝ)) =
      OMA.S_mo_331926.modulus (fun _ : OMA.S_mo_331926.Space n => (0 : ℝ)) := by
    funext x ε
    simp only [OMA.S_mo_331926.modulus, sub_self]
  have h0 : OMA.S_mo_331926.GlobalBV (fun _ : OMA.S_mo_331926.Space n => (0 : ℝ)) :=
    ⟨integrable_zero _ _ _, 0, fun φ _ _ _ => by simp⟩
  have h0V := (hV _ measurable_const).mp h0
  rw [← hmod] at h0V
  have h1 := ((hV _ measurable_const).mpr h0V).1
  have hfin : IsFiniteMeasure (volume : Measure (OMA.S_mo_331926.Space n)) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1
  have huniv : (volume : Measure (OMA.S_mo_331926.Space n)) Set.univ = ⊤ := by
    rw [volume_pi, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_univ]
    exact ENNReal.top_pow hn.ne'
  exact measure_ne_top _ _ huniv
