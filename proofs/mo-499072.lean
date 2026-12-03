import OMAStatements.S_mo_499072
import Mathlib

/-!
Part 1: conjugate matrices have the same characteristic polynomial (`Matrix.charpoly_mul_comm`).
Part 2: with `A * A = p • 1`, block products give `F₀ * F₀ = F₁ * V₁ = V₁ * F₁ = p • 1`,
`F₁ * F₁ = p • 1 + E` with `E * E = 0`, so fourth powers are divisible by `p`. The charpolys agree
(block upper triangular). A conjugating unit would force `E * U = 0`, hence `E = 0`, but `E` has
an entry equal to `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · intro n F F' U h
    have hF' : F' = (U : Matrix (Fin n) (Fin n) ℤ_[p]) * F *
        (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ_[p]) := by rw [h, mul_assoc, Units.mul_inv, mul_one]
    rw [hF', mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, Units.inv_mul, mul_one]
  · intro A F₀ F₁ V₁
    have hA : A = !![0, (p : ℤ_[p]); 1, 0] := rfl
    have e0 : F₀ = Matrix.fromBlocks A 0 0 A := rfl
    have e1 : F₁ = Matrix.fromBlocks A 1 0 A := rfl
    have e2 : V₁ = Matrix.fromBlocks A (-1) 0 A := rfl
    clear_value V₁ F₁ F₀ A
    have hAA : A * A = (p : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
      rw [hA]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hdiv : ∀ (M G : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]),
        M = (p : ℤ_[p]) • G → ∀ i j, (p : ℤ_[p]) ∣ M i j := by
      intro M G h i j
      rw [h, Matrix.smul_apply, smul_eq_mul]
      exact Dvd.intro _ rfl
    have hEsq : ∀ B : Matrix (Fin 2) (Fin 2) ℤ_[p],
        (Matrix.fromBlocks 0 B 0 0 : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]) *
          Matrix.fromBlocks 0 B 0 0 = 0 := by
      intro B
      rw [Matrix.fromBlocks_multiply]
      simp
    have key : ∀ E : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p], E * E = 0 →
        ((p : ℤ_[p]) • 1 + E) * ((p : ℤ_[p]) • 1 + E) =
          (p : ℤ_[p]) • ((p : ℤ_[p]) • 1 + E + E) := by
      intro E hE
      simp only [add_mul, mul_add, hE, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_add, add_zero]
    have h00 : F₀ * F₀ = (p : ℤ_[p]) • 1 := by
      rw [e0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hAA]
    have h11 : F₁ * V₁ = (p : ℤ_[p]) • 1 := by
      rw [e1, e2, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hAA]
    have h12 : V₁ * F₁ = (p : ℤ_[p]) • 1 := by
      rw [e1, e2, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hAA]
    have hF1 : F₁ * F₁ = (p : ℤ_[p]) • 1 + Matrix.fromBlocks 0 (A + A) 0 0 := by
      rw [e1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add]
      simp [hAA]
    have hV1 : V₁ * V₁ = (p : ℤ_[p]) • 1 + Matrix.fromBlocks 0 (-A + -A) 0 0 := by
      rw [e2, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add]
      simp [hAA]
    have pow4 : ∀ M : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p],
        M ^ 4 = (M * M) * (M * M) := by
      intro M
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
    unfold OMA.S_mo_499072.IsDieudonnePair
    refine ⟨⟨h00, h00, 2, fun i j => ⟨?_, ?_⟩⟩, ⟨h11, h12, 4, fun i j => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · exact hdiv _ 1 (by rw [pow_two, h00]) i j
    · exact hdiv _ 1 (by rw [pow_two, h00]) i j
    · exact hdiv _ _ (by rw [pow4, hF1, key _ (hEsq _)]) i j
    · exact hdiv _ _ (by rw [pow4, hV1, key _ (hEsq _)]) i j
    · rw [e0, e1, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
    · rintro ⟨U, hU⟩
      have h2 : (U : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]) * (F₀ * F₀) =
          (F₁ * F₁) * U := by
        rw [← mul_assoc, hU, mul_assoc F₁ (U : Matrix OMA.S_mo_499072.Index
          OMA.S_mo_499072.Index ℤ_[p]) F₀, hU, ← mul_assoc]
      rw [h00, hF1, Matrix.mul_smul, mul_one, add_mul, Matrix.smul_mul, one_mul] at h2
      have hEU : Matrix.fromBlocks 0 (A + A) 0 0 *
          (U : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]) = 0 := by
        simpa using h2
      have hE0 : (Matrix.fromBlocks 0 (A + A) 0 0 :
          Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]) = 0 := by
        have := congrArg (· * (↑U⁻¹ : Matrix OMA.S_mo_499072.Index OMA.S_mo_499072.Index ℤ_[p]))
          hEU
        simpa [mul_assoc] using this
      have := congrFun (congrFun hE0 (Sum.inl 1)) (Sum.inr 0)
      simp [hA] at this
