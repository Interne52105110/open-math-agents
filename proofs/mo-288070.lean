import OMAStatements.S_mo_288070
import Mathlib

/-!
Use the rows (T, -t) and (1, 0) to eliminate the positive power.
Split off the second basis vector from an effective negative class.
For its image under an isometry the equation b(b-a)=1 forces the same class.
-/

open OMA.S_mo_288070 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    let A : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹] := ![![T 1, -C t], ![C 1, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹] := ![![C 1, 0], ![T (-1), C t]]
    refine ⟨A, B, ?_, ?_, ⟨t, ht, ?_⟩, ⟨t, ht, ?_⟩, ?_⟩
    · intro i j n hn
      have h : n ≠ 0 := by omega
      have k : (1 : ℤ) ≠ n := by omega
      fin_cases i <;> fin_cases j <;> simp [A, ← map_neg, h, k, -map_one]
    · intro i j n hn
      have h : n ≠ 0 := by omega
      have k : (-1 : ℤ) ≠ n := by omega
      fin_cases i <;> fin_cases j <;> simp [B, h, k, -map_one]
    · simp [A]
    · simp [B]
    · have h : (T 1 : ℂ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
      ext i j : 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change T 1 * T (-1) + -C t * 0 = C (1 : ℂ)
        rw [h, mul_zero, add_zero, map_one]
      · change T 1 * C t + -C t * T 1 = 0
        rw [neg_mul, mul_comm (C t), add_neg_cancel]
      · change C (1 : ℂ) * T (-1) + 0 * 0 = T (-1)
        rw [map_one, one_mul, zero_mul, add_zero]
      · change C (1 : ℂ) * C t + 0 * T 1 = C t
        rw [map_one, one_mul, zero_mul, add_zero]
  · rintro ⟨a,b⟩ ⟨⟨ha,hb⟩, _, ind⟩ neg
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a * b + b * a - 2 * b * b < 0 at neg
    have pos : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at neg
    have h := ind (0,1) (a,b-1) (by unfold IsEff; decide) ⟨ha, by change 0 ≤ b - 1; omega⟩
      (by simp)
    simp at h
    exact Prod.ext h.1 (show b = 1 by omega)
  · intro φ iso eff
    have h := iso (0,1) (0,1)
    have e := (eff (0,1)).mpr (by unfold IsEff; decide)
    generalize φ (0,1) = x at h e ⊢
    obtain ⟨a,b⟩ := x
    change a * b + b * a - 2 * b * b = 0 * 1 + 1 * 0 - 2 * 1 * 1 at h
    obtain ⟨ha,hb⟩ := e
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    have eq : b * (b - a) = 1 := by linarith
    have pos : 0 < b - a := by
      by_contra! hn
      exact absurd (mul_nonpos_of_nonneg_of_nonpos hb hn) (by rw [eq]; decide)
    have le : b ≤ 1 := by nlinarith [mul_nonneg hb (show 0 ≤ b - a - 1 by omega)]
    exact Prod.ext (show a = 0 by omega) (show b = 1 by omega)
  · intro x hx
    exact add_nonneg (mul_nonneg hx.1 hx.2) (mul_nonneg hx.2 hx.1)
