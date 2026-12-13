import OMAStatements.S_mo_387402
import Mathlib

/-!
Cancel the positive coefficient and expand squared norms.
The squared distance gives the bound and characterizes equality.
-/

open OMA.S_mo_387402 in
theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n x y η
  constructor
  · rintro (rfl | rfl) <;> simp
  intro hn hx h
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) :=
    div_pos (by linarith) (by linarith)
  have he := (mul_eq_zero.mp h).resolve_left hp.ne'
  rw [inner_sub_right, inner_add_right, hx, add_zero, real_inner_self_eq_norm_sq] at he
  have e := sub_eq_zero.mp he
  have d := norm_sub_sq_real x y
  rw [← e] at d
  have le : ‖x‖ ≤ ‖y‖ := by nlinarith [norm_nonneg y, sq_nonneg ‖x - y‖]
  refine ⟨e, ?_, le, ⟨?_, fun hxy => by rw [hxy]⟩, ?_⟩
  · have a := norm_sub_sq_real x ((1 / 2 : ℝ) • y)
    rw [real_inner_smul_right, ← e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at a
    nlinarith [norm_nonneg (x - (1 / 2 : ℝ) • y), norm_nonneg y]
  · intro hxy
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [hxy] at d
    nlinarith
  · intro hy
    rw [hy, norm_zero] at le
    exact norm_le_zero_iff.mp le
