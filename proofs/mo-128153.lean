import OMAStatements.S_mo_128153
import Mathlib

/-!
Expand the Hamiltonian vector in coordinate directions. Each pair cancels in
the energy derivative, and symmetry of the second derivative gives zero divergence.
-/

open OMA.S_mo_128153 in
theorem OMA.solution : type_of% @OMA.S_mo_128153.main := by
  intro n H h z
  let E := (Fin n → ℝ) × (Fin n → ℝ)
  let q : Fin n → E := fun i => (Pi.single i 1, 0)
  let p : Fin n → E := fun i => (0, Pi.single i 1)
  constructor
  · have he : hamVec H z = ∑ i, (dP i H z • q i - dQ i H z • p i) := by
      change hamVec H z = ∑ i, ((dP i H z • Pi.single i (1 : ℝ) - dQ i H z • (0 : Fin n → ℝ)),
        (dP i H z • (0 : Fin n → ℝ) - dQ i H z • Pi.single i (1 : ℝ)))
      ext j <;> simp [hamVec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [he, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sub, map_smul, map_smul]
    change dP i H z * dQ i H z - dQ i H z * dP i H z = 0
    ring
  · have hd : DifferentiableAt ℝ (fderiv ℝ H) z :=
      (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    have ev (v w : E) : fderiv ℝ (fun x => fderiv ℝ H x v) z w =
        fderiv ℝ (fderiv ℝ H) z w v := by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    apply Finset.sum_eq_zero
    intro i _
    change fderiv ℝ (fun x => fderiv ℝ H x (p i)) z (q i) +
      fderiv ℝ (fun x => -fderiv ℝ H x (q i)) z (p i) = 0
    rw [fderiv_fun_neg, neg_apply, ev, ev,
      (h.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) (q i) (p i), add_neg_cancel]
