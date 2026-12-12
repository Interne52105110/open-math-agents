import OMAStatements.S_mo_422802
import Mathlib

/-!
Antisymmetry is immediate. For gauge invariance, `∂_μ (A_ν + ∂_ν χ) - ∂_ν (A_μ + ∂_μ χ)` splits
by linearity of `fderiv`, and the mixed second derivatives `∂_μ ∂_ν χ` and `∂_ν ∂_μ χ` agree by
the symmetry of the second derivative of a `C²` function (`ContDiffAt.isSymmSndFDerivAt`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  refine ⟨?_, by unfold OMA.S_mo_422802.fieldStrength; ring⟩
  have hdf : Differentiable ℝ (fderiv ℝ χ) :=
    (hχ.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
  have hsym := (hχ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have key : ∀ v w : Fin d → ℝ,
      fderiv ℝ (fun y => fderiv ℝ χ y v) x w = fderiv ℝ (fderiv ℝ χ) x w v := by
    intro v w
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const v)]
    simp
  have hdv : ∀ v : Fin d → ℝ, DifferentiableAt ℝ (fun y => fderiv ℝ χ y v) x :=
    fun v => (hdf x).clm_apply (differentiableAt_const v)
  have hAd : ∀ m : Fin d, DifferentiableAt ℝ (A m) x :=
    fun m => (hA m).differentiable one_ne_zero x
  unfold OMA.S_mo_422802.fieldStrength OMA.S_mo_422802.gaugeTransform OMA.S_mo_422802.partialD
  rw [fderiv_fun_add (hAd ν) (hdv _), fderiv_fun_add (hAd μ) (hdv _), add_apply, add_apply,
    key, key, hsym (Pi.single μ 1) (Pi.single ν 1)]
  ring
