import OMAStatements.S_mo_42015
import Mathlib

/-!
For a unitary u, det u * det (u⁻¹ * 1) = det (u * u⁻¹) = 1, so both integrands are the constant
function 1. Hence I gives the same value on both: 1 / 1 = 1 / det (diag 1 q) = 1 / q, which forces
q = 1 (and q = 0 is impossible since 1 / 0 = 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  intro q hq ⟨I, h1, h2⟩
  have e : (fun u : OMA.S_mo_42015.U => u.val.det * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det)) =
      (fun _ => (1 : ℂ) * 1) := by
    funext u
    calc u.val.det * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det)
        = ((u * (u⁻¹ * 1) : OMA.S_mo_42015.U).val).det := (Matrix.det_mul _ _).symm
      _ = 1 * 1 := by rw [mul_one, mul_inv_cancel]; simp
  rw [e, h1] at h2
  have hd : (OMA.S_mo_42015.rho q).det = q := by
    rw [OMA.S_mo_42015.rho, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have h1' : ((1 : OMA.S_mo_42015.U).val).det = 1 := by simp
  rw [hd, h1'] at h2
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0, div_zero, div_one] at h2
    exact one_ne_zero h2
  · apply hq
    rw [div_one, eq_div_iff h0, one_mul] at h2
    exact h2
