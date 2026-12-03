import OMAStatements.S_mo_352230
import Mathlib

/-!
The statement is false. Take n = 2 with one block per index and unit variance, and the
symmetric matrices with zero diagonal and off-diagonal entry c. Sample M uses c = 1, -1 and
sample N uses c = 2, -2, 0, 0, 0, 0, 0, 0: both have entry mean 0 and mean square 1. The
characteristic polynomial X^2 - c^2 has 0 as a root exactly when c = 0, so the averaged
mass at 0 vanishes for M and is positive for N.
-/

open OMA.S_mo_352230 Matrix Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352230.main) := by
  intro h
  have htri : ∀ c : ℝ, blockTridiagonal (fun i : Fin 2 => (i : Fin (0 + 2))) !![0, c; c, 0] := by
    intro c
    refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i j h1 h2 => ?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · rfl
  have hmom : ∀ {s : ℕ} (c : Fin s → ℝ), average c = 0 → average (fun a => c a ^ 2) = 1 →
      hasMoments (fun i : Fin 2 => (i : Fin (0 + 2))) (fun _ => 1)
        (fun a => !![0, c a; c a, 0]) := by
    intro s c h0 h1
    refine ⟨fun a => htri (c a), fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact ⟨h0, h1⟩
    · simp at hij
    · simp at hij
  have hcp : ∀ c : ℝ, (!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.eval 0 = -(c * c) := by
    intro c
    rw [Matrix.charpoly_fin_two, Matrix.det_fin_two_of]
    simp
  have hm0 : ∀ c : ℝ, c ≠ 0 →
      (!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 0 = 0 := by
    intro c hc
    apply Polynomial.rootMultiplicity_eq_zero
    intro hr
    have h2 : (!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.eval 0 = 0 := hr
    rw [hcp] at h2
    exact neg_ne_zero.mpr (mul_ne_zero hc hc) h2
  have hpos : 0 < (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 0 := by
    rw [Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]
    exact (hcp 0).trans (by ring)
  have hMa : average (![1, -1] : Fin 2 → ℝ) = 0 := by
    rw [average, Fin.sum_univ_two]
    norm_num
  have hMb : average (fun a => (![1, -1] : Fin 2 → ℝ) a ^ 2) = 1 := by
    rw [average, Fin.sum_univ_two]
    norm_num
  have hNa : average (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) = 0 := by
    rw [average, Fin.sum_univ_eight]
    show ((2 : ℝ) + -2 + 0 + 0 + 0 + 0 + 0 + 0) / ((8 : ℕ) : ℝ) = 0
    norm_num
  have hNb : average (fun a => (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a ^ 2) = 1 := by
    rw [average, Fin.sum_univ_eight]
    show ((2 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) /
      ((8 : ℕ) : ℝ) = 1
    norm_num
  have hM0 : spectralMass (n := 2)
      (fun a => !![0, (![1, -1] : Fin 2 → ℝ) a; (![1, -1] : Fin 2 → ℝ) a, 0]) 0 = 0 := by
    simp only [spectralMass, average, Fin.sum_univ_two]
    rw [hm0 ((![1, -1] : Fin 2 → ℝ) 0) (by norm_num), hm0 ((![1, -1] : Fin 2 → ℝ) 1) (by norm_num)]
    simp
  have hN0 : 0 < spectralMass (n := 2)
      (fun a => !![0, (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a;
        (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a, 0]) 0 := by
    simp only [spectralMass, average]
    apply div_pos _ (by norm_num)
    have e : (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) 2 = 0 := by simp
    have h2 : (0 : ℝ) < ((!![0, (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) 2;
        (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity
          0 : ℝ) / ((2 : ℕ) : ℝ) := by
      rw [e]
      apply div_pos
      · exact_mod_cast hpos
      · norm_num
    refine lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun a : Fin 8 =>
      ((!![0, (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a;
        (![2, -2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity
          0 : ℝ) / ((2 : ℕ) : ℝ)) (fun a _ => ?_) (Finset.mem_univ (2 : Fin 8)))
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have := h 0 2 2 8 (by norm_num) (by norm_num) (fun i => i) (fun b => ⟨b, rfl⟩) (fun _ => 1) _ _
    (hmom _ hMa hMb) (hmom _ hNa hNb) 0
  linarith
