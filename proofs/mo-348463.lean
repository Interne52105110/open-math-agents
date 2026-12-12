import OMAStatements.S_mo_348463
import Mathlib

/-!
The density is Mathlib's `gaussianPDFReal m dt`. The log-ratio of the two densities is
the affine function `v * (y - x) - v ^ 2 * dt / 2`, whose mean under `N(x + v dt, dt)`
is `v ^ 2 * dt / 2`. The second integrand is identically zero since `log (g / g) = 0`.
-/

open ProbabilityTheory MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v dt hdt
  let V : NNReal := ⟨dt, hdt.le⟩
  have hV : V ≠ 0 := by
    intro h
    have h' : (V : ℝ) = 0 := by rw [h]; rfl
    exact hdt.ne' h'
  have hg : ∀ m y, 0 < OMA.S_mo_348463.gaussDensity m dt y :=
    fun m y => gaussianPDFReal_pos m V y hV
  refine ⟨?_, ?_⟩
  · have hc : (Real.sqrt (2 * Real.pi * dt))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have hlog : ∀ y, Real.log (OMA.S_mo_348463.gaussDensity (x + v * dt) dt y /
        OMA.S_mo_348463.gaussDensity x dt y) = v * (y - x) - v ^ 2 * dt / 2 := by
      intro y
      unfold OMA.S_mo_348463.gaussDensity
      rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, Real.log_exp]
      linear_combination (v * (y - x) - v ^ 2 * dt / 2) * mul_inv_cancel₀ hdt.ne'
    have hfun : (fun y => OMA.S_mo_348463.gaussDensity (x + v * dt) dt y *
        Real.log (OMA.S_mo_348463.gaussDensity (x + v * dt) dt y /
          OMA.S_mo_348463.gaussDensity x dt y)) =
        fun y => gaussianPDFReal (x + v * dt) V y • (v * (y - x) - v ^ 2 * dt / 2) := by
      funext y
      rw [hlog y]
      rfl
    have hId : Integrable (fun y : ℝ => y) (gaussianReal (x + v * dt) V) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
    have hInt1 : Integrable (fun y : ℝ => v * (y - x)) (gaussianReal (x + v * dt) V) :=
      (hId.sub (integrable_const x)).const_mul v
    rw [hfun, ← integral_gaussianReal_eq_integral_smul hV,
      integral_sub hInt1 (integrable_const _), integral_const_mul,
      integral_sub hId (integrable_const _), integral_id_gaussianReal]
    simp
    ring
  · have hfun : (fun y => OMA.S_mo_348463.gaussDensity (x + v * dt) dt y *
        Real.log (OMA.S_mo_348463.gaussDensity (x + v * dt) dt y /
          OMA.S_mo_348463.gaussDensity (x + v * dt) dt y)) = fun _ => (0 : ℝ) := by
      funext y
      rw [div_self (hg _ y).ne', Real.log_one, mul_zero]
    rw [hfun, integral_zero]
