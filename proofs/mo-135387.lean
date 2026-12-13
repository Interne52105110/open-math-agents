import OMAStatements.S_mo_135387
import Mathlib

/-!
The product has an expanding eigenvalue. Apply a hypothetical
vanishing power of the difference to the corresponding eigenvector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  rintro U V rfl rfl
  have hm : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 2, 1] =
      !![5, 2; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm]
  refine ⟨rfl, ?_⟩
  intro k hk hnil
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![5, 2; 2, 1]
  let r : ℝ := 3 + 2 * Real.sqrt 2
  let v : Fin 2 → ℂ := ![1 + (Real.sqrt 2 : ℂ), 1]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hv : M.mulVec v = (r : ℂ) • v := by
    funext i
    fin_cases i <;> norm_num [M, v, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -2 * hs
    · ring
  have hp (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (h : A.mulVec v = z • v)
      (n : ℕ) : (A ^ n).mulVec v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ']
  have hd : (M ^ k - 1).mulVec v = ((r : ℂ) ^ k - 1) • v := by
    rw [Matrix.sub_mulVec, hp M r hv, Matrix.one_mulVec, sub_smul, one_smul]
  obtain ⟨n, hn⟩ := hnil
  have h := hp _ _ hd n
  change (M ^ k - 1) ^ n = 0 at hn
  rw [hn, Matrix.zero_mulVec] at h
  have hc := congrFun h 1
  have hr : 1 < r := by unfold r; linarith [Real.sqrt_nonneg 2]
  have hnz : (r : ℂ) ^ k ≠ 1 := by exact_mod_cast (one_lt_pow₀ hr hk.ne').ne'
  exact (pow_ne_zero n (sub_ne_zero.mpr hnz)) (by simpa [v] using hc.symm)
