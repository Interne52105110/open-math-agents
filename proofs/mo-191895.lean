import OMAStatements.S_mo_191895
import Mathlib

/-!
Bound powers by induction, including the identity on the zero space.
The difference of consecutive powers telescopes to the boundary terms.
-/

open OMA.S_mo_191895 in
theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hp (m : ℕ) : ‖T ^ m‖ ≤ 1 := by
    induction m with
    | zero => rw [pow_zero]; exact h1
    | succ m ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) h)
  have he : (T - 1) * cesaroAvg E T n = (n : ℝ)⁻¹ • (T ^ n - 1) := by
    unfold cesaroAvg
    rw [mul_smul_comm, Finset.mul_sum]
    have step (i : ℕ) : (T - 1) * T ^ i = T ^ (i + 1) - T ^ i := by
      rw [sub_mul, one_mul, pow_succ']
    simp_rw [step]
    rw [Finset.sum_range_sub, pow_zero]
  refine ⟨?_, ?_, he, ?_⟩
  · unfold cesaroAvg
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
    apply (inv_mul_le_iff₀ hn').mpr
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hp i)
  · unfold cesaroAvg
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact congrArg (fun x : E →L[ℝ] E => (n : ℝ)⁻¹ • x)
      (Finset.sum_congr rfl fun i _ => (Commute.refl T).pow_right i)
  · rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hp n]))
      (inv_nonneg.mpr hn'.le)
