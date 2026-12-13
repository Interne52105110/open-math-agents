import OMAStatements.S_mo_51449
import Mathlib

/-!
Split the exponential into commuting factors and differentiate the product.
For the triangular example, conjugate a diagonal matrix by a shear near one.
-/

open NormedSpace Matrix Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_51449.main := by
  constructor
  · intro E _ _ _ A B w t v h hw
    let _ : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
    have hc : Commute A B := h
    have split (s : ℝ) := NormedSpace.exp_add_of_commute ((hc.smul_left s).smul_right (w s))
    simp_rw [split]
    have hd := (hasDerivAt_exp_smul_const' A t).mul
      ((hasDerivAt_exp_smul_const' B (w t)).scomp t hw)
    rw [add_mul, ← mul_assoc A, smul_mul_assoc,
      ← mul_assoc B, ← (hc.smul_left t).exp_left.eq, mul_assoc (exp (t • A)),
      ← mul_smul_comm]
    exact hd
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    constructor
    · intro h
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      norm_num [Matrix.mul_apply, Fin.sum_univ_two] at hh
    have formula (s : ℝ) (hs : s ≠ 0) :
        exp (s • A + (s ^ 2) • B) =
          !![exp (s ^ 2), (exp (s ^ 2) - 1) / s; 0, 1] := by
      let U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
        ⟨!![1, -s⁻¹; 0, 1], !![1, s⁻¹; 0, 1],
          by ext i j; fin_cases i <;> fin_cases j <;>
               simp [Matrix.mul_apply, Fin.sum_univ_two],
          by ext i j; fin_cases i <;> fin_cases j <;>
               simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
      have he : s • A + (s ^ 2) • B =
          U.val * diagonal ![s ^ 2, 0] * (U⁻¹).val := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
          simp [A, B, U]
        field_simp
      rw [he, Matrix.exp_units_conj, Matrix.exp_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Pi.coe_exp] <;>
        simp [U, div_eq_mul_inv, sub_mul]
      exact (sub_eq_add_neg _ _).symm
    have heq : (fun s : ℝ => exp (s • A + (s ^ 2) • B) 0 1) =ᶠ[𝓝 (1 : ℝ)]
        fun s => (exp (s ^ 2) - 1) / s := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs
      rw [formula s hs]
      rfl
    have hd := (((hasDerivAt_exp (x := (1 : ℝ) ^ 2)).comp 1
      ((hasDerivAt_id' (1 : ℝ)).pow 2)).sub_const 1).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
    have hf := formula 1 one_ne_zero
    rw [one_pow] at hf
    change deriv (fun s : ℝ => exp (s • A + (s ^ 2) • B) 0 1) 1 ≠
      ((A + (2 : ℝ) • B) * exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1
    rw [heq.deriv_eq, hf]
    intro h
    have hd' : deriv (fun s : ℝ => (exp (s ^ 2) - 1) / s) 1 = _ := hd.deriv
    rw [hd'] at h
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h
    have hb := Real.exp_one_gt_d9
    rw [Real.exp_eq_exp_ℝ] at hb
    linarith
