import OMAStatements.S_mo_144257
import Mathlib

/-!
Pointwise |x-y|^p ≤ (2 max(|x|,|y|))^p ≤ (2|x|)^p + (2|y|)^p. Integrating against the joint
measure and using that its two marginals are the laws of μ and ν gives the bound for every
admissible f, hence for the supremum (the martingale condition is not needed).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_144257.main := by
  intro μ ν p hp
  have hp0 : 0 ≤ p := by linarith
  refine iSup₂_le (fun f hf => ?_)
  obtain ⟨-, -, h1, h2, -⟩ := hf
  have hpt : ∀ z : ℝ × ℝ, ENNReal.ofReal (|z.1 - z.2| ^ p) ≤
      ENNReal.ofReal ((2 * |z.1|) ^ p) + ENNReal.ofReal ((2 * |z.2|) ^ p) := by
    intro z
    have h3 : |z.1 - z.2| ≤ |z.1| + |z.2| :=
      abs_le.mpr ⟨by linarith [neg_abs_le z.1, le_abs_self z.2],
        by linarith [le_abs_self z.1, neg_le_abs z.2]⟩
    rcases le_total |z.1| |z.2| with hle | hle
    · exact le_trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0)) le_add_self
    · exact le_trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0)) le_self_add
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((2 * |x|) ^ p)) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp0).comp
      (continuous_const.mul continuous_abs))).measurable
  calc ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| ^ p) ∂OMA.S_mo_144257.joint f
      ≤ ∫⁻ z, (ENNReal.ofReal ((2 * |z.1|) ^ p) + ENNReal.ofReal ((2 * |z.2|) ^ p))
          ∂OMA.S_mo_144257.joint f := lintegral_mono hpt
    _ = ∫⁻ z, ENNReal.ofReal ((2 * |z.1|) ^ p) ∂OMA.S_mo_144257.joint f +
          ∫⁻ z, ENNReal.ofReal ((2 * |z.2|) ^ p) ∂OMA.S_mo_144257.joint f :=
        lintegral_add_left (hm.comp measurable_fst) _
    _ = _ := by
        rw [← h1, ← h2, lintegral_map hm measurable_fst, lintegral_map hm measurable_snd]
