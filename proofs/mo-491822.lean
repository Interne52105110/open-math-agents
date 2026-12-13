import OMAStatements.S_mo_491822
import Mathlib

/-!
Rescale the given functional by the reciprocal of its positive real value on q.
-/

open OMA.S_mo_491822 in
theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq _ _ τ hp hi Φ he hc hpos
  let z := τ ⟨q, hq⟩
  have hz : z ≠ 0 := fun h => hp.ne' (congrArg Complex.re h)
  refine ⟨z⁻¹ • Φ, ?_, ?_, ?_, ?_⟩
  · change z⁻¹ * Φ q = 1
    rw [show Φ q = z from he ⟨q, hq⟩, inv_mul_cancel₀ hz]
  · intro a _ _
    change z⁻¹ * Φ a = _
    rw [he]
  · intro a ha _ _ T _ _
    simp only [LinearMap.smul_apply, hc a ha T]
  · intro T
    obtain ⟨hr, him⟩ := hpos T
    have hz' : z = (z.re : ℂ) := by
      exact Complex.ext rfl hi
    change 0 ≤ (z⁻¹ * _).re ∧ (z⁻¹ * _).im = 0
    rw [hz', ← Complex.ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im, him, mul_nonneg (inv_nonneg.mpr (show 0 ≤ z.re from hp.le)) hr]
