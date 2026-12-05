import OMAStatements.S_mo_478245
import Mathlib

/-!
The statement fails for k = 2 and d = 0. Given a finite catalog C, let N exceed every absolute
entry of every matrix in C, and take A = diag(2N, 0): symmetric, even diagonal, determinant 0.
Any B congruent to A has the form V A Vᵀ, so every entry of B is a multiple of 2N; B is nonzero
since A is, so some entry of B has absolute value at least 2N > N, which is impossible for B in C.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478245.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 0
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 1 + ∑ B ∈ C, ∑ i, ∑ j, |B i j| := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have := Finset.sum_nonneg (s := C) (f := fun B' : Matrix (Fin 2) (Fin 2) ℤ => ∑ i', ∑ j', |B' i' j'|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    linarith
  have hbound : ∀ B ∈ C, ∀ i j, |B i j| < N := by
    intro B hB i j
    have h1 : |B i j| ≤ ∑ j', |B i j'| :=
      Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', |B i j'| ≤ ∑ i', ∑ j', |B i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    have h3 : ∑ i', ∑ j', |B i' j'| ≤ ∑ B' ∈ C, ∑ i', ∑ j', |B' i' j'| :=
      Finset.single_le_sum (f := fun B' : Matrix (Fin 2) (Fin 2) ℤ => ∑ i', ∑ j', |B' i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hB
    linarith
  have hsymm : (!![2 * N, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSymm :=
    Matrix.IsSymm.ext (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  have heven : ∀ i, Even ((!![2 * N, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) i i) := by
    intro i
    fin_cases i
    · exact ⟨N, show 2 * N = N + N by ring⟩
    · exact ⟨0, rfl⟩
  have hdet : (!![2 * N, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  obtain ⟨B, hBC, U, hU⟩ := hC _ hsymm heven hdet
  have hB : B = (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * !![2 * N, 0; 0, 0] *
      (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).transpose := by
    rw [hU]
    have e1 : (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 := Units.inv_mul U
    have e2 : (↑U : Matrix (Fin 2) (Fin 2) ℤ).transpose * (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).transpose = 1 := by
      rw [← Matrix.transpose_mul, e1, Matrix.transpose_one]
    calc B = ((↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) * B *
          ((↑U : Matrix (Fin 2) (Fin 2) ℤ).transpose * (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).transpose) := by
          rw [e1, e2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hent : ∀ i j, B i j = (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (2 * N) *
      (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) j 0 := by
    intro i j
    rw [hB]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hB0 : B = 0 := Matrix.ext hcon
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hU
    simp [hB0] at this
    omega
  have hdvd : 2 * N ∣ |B i j| :=
    (dvd_abs _ _).mpr ⟨(↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) j 0,
      by rw [hent]; ring⟩
  have hle := Int.le_of_dvd (abs_pos.mpr hij) hdvd
  have hlt := hbound B hBC i j
  linarith
