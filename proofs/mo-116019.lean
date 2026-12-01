import OMAStatements.S_mo_116019

/-!
Write `A = (A₀ | A₁)`, `A' = (Q | A₁)` and `D = diag(R, 1)`, so that `A = A' D`.

*Second part.*  `det A = det A' · det D`, so `A'` is invertible and `A'⁻¹ = D A⁻¹`.
Both `‖A‖` and `‖A⁻¹‖` are at least `1`, because `A` has a column of length `1`.  Since `Q` is an
isometry, `|D (u, w)|² = |A (u, 0)|² + |w|² ≤ ‖A‖² |(u, w)|²`, hence `‖A'⁻¹‖ ≤ ‖A‖ ‖A⁻¹‖`.
In the same way `|(t, w)|² ≤ ‖A⁻¹‖² |D (t, w)|²`, and with `y = A⁻¹ A' v` (so `A y = A' v` and
`D y = v`) this gives `|A' v| ≤ ‖A‖ |y| ≤ ‖A‖ ‖A⁻¹‖ |v|`.

*First part.*  Take `A = [[1, 4/5, 6], [0, 3/5, 2], [0, 0, 2]]`, `Q = [[1, 0], [0, 1], [0, 0]]` and
`R = [[1, 4/5], [0, 3/5]]`, so `A' = [[1, 0, 6], [0, 1, 2], [0, 0, 2]]`.  Explicit sums of squares
give `‖A‖ ≤ 7` and `‖A⁻¹‖ ≤ 3`, and the test vectors `(3, 1, 22)` and `(3, 1, -10)` give
`‖A'‖² ≥ 44` and `‖A'⁻¹‖² ≥ 11`, so the condition number of `A'` exceeds `21`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
open OMA.S_mo_116019

namespace MO116019

/-- The squared euclidean length of a vector. -/
def sq {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

theorem sq_nn {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ sq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem sq_elim {α β : Type} [Fintype α] [Fintype β] (u : α → ℝ) (w : β → ℝ) :
    sq (Sum.elim u w) = sq u + sq w := by
  simp [sq, Fintype.sum_sum_type]

theorem sq_zero {ι : Type} [Fintype ι] : sq (0 : ι → ℝ) = 0 := by
  simp [sq]

theorem sq_mulVec_le {μ ν : Type} [Fintype μ] [Fintype ν] [DecidableEq ν] (M : Matrix μ ν ℝ)
    (v : ν → ℝ) : sq (M *ᵥ v) ≤ ‖M‖ ^ 2 * sq v := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h1 : ‖(EuclideanSpace.equiv μ ℝ).symm (M *ᵥ v)‖ ^ 2 = sq (M *ᵥ v) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ν)‖ ^ 2 = sq v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem opNorm_le {μ ν : Type} [Fintype μ] [Fintype ν] [DecidableEq ν] (M : Matrix μ ν ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : ν → ℝ, sq (M *ᵥ v) ≤ C ^ 2 * sq v) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact h x.ofLp

theorem sq_isometry {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (Q : Matrix α β ℝ)
    (hQ : Qᵀ * Q = 1) (u : β → ℝ) : sq (Q *ᵥ u) = sq u := by
  have h : ∀ {ι : Type} [Fintype ι] (v : ι → ℝ), sq v = v ⬝ᵥ v := fun v => by
    simp [sq, dotProduct, pow_two]
  rw [h, h, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem part2 (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ) (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hS : Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧ cond (fromCols Q A₁) ≤ cond (fromCols A₀ A₁) ^ 2 := by
  obtain ⟨hcol, hQ, -, hA₀, hdet⟩ := hS
  have hfac : fromCols A₀ A₁ = fromCols Q A₁ * fromBlocks R 0 0 1 := by
    rw [fromCols_mul_fromBlocks, hA₀]
    simp
  have hdet' : IsUnit (fromCols Q A₁).det := by
    rw [hfac, det_mul] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hinv : (fromCols Q A₁)⁻¹ = fromBlocks R 0 0 1 * (fromCols A₀ A₁)⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← hfac, mul_nonsing_inv _ hdet]
  have hAu : ∀ u : Fin m → ℝ, sq (fromCols A₀ A₁ *ᵥ Sum.elim u 0) = sq (R *ᵥ u) := by
    intro u
    rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero, hA₀, ← mulVec_mulVec, sq_isometry Q hQ]
  have hDv : ∀ (u : Fin m → ℝ) (w : Fin k → ℝ),
      (fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) *ᵥ Sum.elim u w =
        Sum.elim (R *ᵥ u) w := by
    intro u w
    rw [fromBlocks_mulVec]
    simp
  -- a unit column
  have hse : sq (Pi.single (Sum.inl ⟨0, hm⟩) (1 : ℝ) : Fin m ⊕ Fin k → ℝ) = 1 := by
    simp [sq, Pi.single_apply]
  have hAe : sq (fromCols A₀ A₁ *ᵥ Pi.single (Sum.inl ⟨0, hm⟩) (1 : ℝ)) = 1 := by
    rw [mulVec_single_one]
    simpa [sq] using hcol ⟨0, hm⟩
  have hA1 : 1 ≤ ‖fromCols A₀ A₁‖ ^ 2 := by
    have h := sq_mulVec_le (fromCols A₀ A₁) (Pi.single (Sum.inl ⟨0, hm⟩) (1 : ℝ))
    rw [hAe, hse, mul_one] at h
    exact h
  have hB1 : 1 ≤ ‖(fromCols A₀ A₁)⁻¹‖ ^ 2 := by
    have h := sq_mulVec_le (fromCols A₀ A₁)⁻¹
      (fromCols A₀ A₁ *ᵥ Pi.single (Sum.inl ⟨0, hm⟩) (1 : ℝ))
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, hAe, hse, mul_one] at h
    exact h
  have hD : ‖(fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ)‖ ≤
      ‖fromCols A₀ A₁‖ := by
    refine opNorm_le _ (norm_nonneg _) fun v => ?_
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Sum.elim u w :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
    rw [hDv, sq_elim, sq_elim, ← hAu]
    have h1 := sq_mulVec_le (fromCols A₀ A₁) (Sum.elim u 0)
    rw [sq_elim, sq_zero, add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right hA1 (sq_nn w)
    linarith
  have hy : ∀ y : Fin m ⊕ Fin k → ℝ,
      sq y ≤ ‖(fromCols A₀ A₁)⁻¹‖ ^ 2 *
        sq ((fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) *ᵥ y) := by
    intro y
    obtain ⟨t, w, rfl⟩ : ∃ t w, y = Sum.elim t w :=
      ⟨y ∘ Sum.inl, y ∘ Sum.inr, (Sum.elim_comp_inl_inr y).symm⟩
    rw [hDv, sq_elim, sq_elim, ← hAu]
    have h1 := sq_mulVec_le (fromCols A₀ A₁)⁻¹ (fromCols A₀ A₁ *ᵥ Sum.elim t 0)
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, sq_elim, sq_zero, add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right hB1 (sq_nn w)
    linarith
  have hA' : ‖fromCols Q A₁‖ ≤ ‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖ := by
    refine opNorm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
    obtain ⟨y, hy1⟩ : ∃ y, fromCols A₀ A₁ *ᵥ y = fromCols Q A₁ *ᵥ v :=
      ⟨(fromCols A₀ A₁)⁻¹ *ᵥ (fromCols Q A₁ *ᵥ v), by
        rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
    have h3 : fromCols Q A₁ *ᵥ
        ((fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) *ᵥ y) =
          fromCols Q A₁ *ᵥ v := by
      rw [mulVec_mulVec, ← hfac, hy1]
    have hy2 : (fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) *ᵥ y = v :=
      calc (fromBlocks R 0 0 1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) *ᵥ y
          = ((fromCols Q A₁)⁻¹ * fromCols Q A₁) *ᵥ (fromBlocks R 0 0 1 *ᵥ y) := by
            rw [nonsing_inv_mul _ hdet', one_mulVec]
        _ = (fromCols Q A₁)⁻¹ *ᵥ (fromCols Q A₁ *ᵥ (fromBlocks R 0 0 1 *ᵥ y)) :=
            (mulVec_mulVec _ _ _).symm
        _ = (fromCols Q A₁)⁻¹ *ᵥ (fromCols Q A₁ *ᵥ v) := by rw [h3]
        _ = v := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet', one_mulVec]
    have h5 := sq_mulVec_le (fromCols A₀ A₁) y
    rw [hy1] at h5
    have h6 := hy y
    rw [hy2] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖fromCols A₀ A₁‖)
    rw [mul_pow, mul_assoc]
    linarith
  refine ⟨hdet', ?_⟩
  have h8 : ‖(fromCols Q A₁)⁻¹‖ ≤ ‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖ := by
    rw [hinv]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  unfold OMA.S_mo_116019.cond
  calc ‖fromCols Q A₁‖ * ‖(fromCols Q A₁)⁻¹‖
      ≤ (‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖) * (‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖) :=
        mul_le_mul hA' h8 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖) ^ 2 := by ring

/-- The upper triangular factor of the example. -/
noncomputable def R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4 / 5; 0, 3 / 5]

/-- The last column of the example. -/
def c : Matrix (Fin 2) (Fin 1) ℝ := !![6; 2]

/-- The matrix `A` of the example. -/
noncomputable def A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks R c 0 !![2]

/-- Its inverse. -/
noncomputable def B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![1, -4 / 3; 0, 5 / 3] !![-5 / 3; -5 / 3] 0 !![1 / 2]

/-- The matrix `A'` of the example. -/
def A' : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks 1 c 0 !![2]

/-- Its inverse. -/
noncomputable def B' : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks 1 !![-3; -1] 0 !![1 / 2]

theorem A_mul_B : A * B = 1 := by
  rw [A, B, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [R, c]

theorem A'_mul_B' : A' * B' = 1 := by
  rw [A', B', fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [c]

theorem sq3 (M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (v : Fin 2 ⊕ Fin 1 → ℝ) :
    sq (M *ᵥ v) =
      (M (Sum.inl 0) (Sum.inl 0) * v (Sum.inl 0) + M (Sum.inl 0) (Sum.inl 1) * v (Sum.inl 1) +
          M (Sum.inl 0) (Sum.inr 0) * v (Sum.inr 0)) ^ 2 +
        (M (Sum.inl 1) (Sum.inl 0) * v (Sum.inl 0) + M (Sum.inl 1) (Sum.inl 1) * v (Sum.inl 1) +
          M (Sum.inl 1) (Sum.inr 0) * v (Sum.inr 0)) ^ 2 +
        (M (Sum.inr 0) (Sum.inl 0) * v (Sum.inl 0) + M (Sum.inr 0) (Sum.inl 1) * v (Sum.inl 1) +
          M (Sum.inr 0) (Sum.inr 0) * v (Sum.inr 0)) ^ 2 := by
  simp [sq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem sq3' (v : Fin 2 ⊕ Fin 1 → ℝ) :
    sq v = v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2 + v (Sum.inr 0) ^ 2 := by
  simp [sq, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem norm_A : ‖A‖ ≤ 7 := by
  refine opNorm_le _ (by norm_num) fun v => ?_
  rw [sq3, sq3']
  simp [A, R, c]
  nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1) / 60 - v (Sum.inr 0) / 8),
    sq_nonneg (v (Sum.inl 1) - 15 / 118 * v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]

theorem norm_B : ‖B‖ ≤ 3 := by
  refine opNorm_le _ (by norm_num) fun v => ?_
  rw [sq3, sq3']
  simp [B]
  nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inl 1) / 6 + 5 / 24 * v (Sum.inr 0)),
    sq_nonneg (v (Sum.inl 1) + 5 / 76 * v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]

theorem norm_A' : 44 ≤ ‖A'‖ ^ 2 := by
  have h := sq_mulVec_le A' (Sum.elim ![3, 1] ![22])
  rw [sq3, sq3'] at h
  generalize ‖A'‖ = n at h ⊢
  simp [A', c] at h
  nlinarith

theorem norm_B' : 11 ≤ ‖B'‖ ^ 2 := by
  have h := sq_mulVec_le B' (Sum.elim ![3, 1] ![-10])
  rw [sq3, sq3'] at h
  generalize ‖B'‖ = n at h ⊢
  simp [B'] at h
  nlinarith

theorem part1 : ∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    Setup A₀ A₁ Q R ∧ cond (fromCols A₀ A₁) < cond (fromCols Q A₁) := by
  have hA : fromCols (fromRows R 0) (fromRows c !![2]) = A := fromCols_fromRows_eq_fromBlocks _ _ _ _
  have hA' : fromCols (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) (fromRows c !![2]) = A' :=
    fromCols_fromRows_eq_fromBlocks _ _ _ _
  refine ⟨fromRows R 0, fromRows c !![2], fromRows 1 0, R, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> norm_num [R, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [transpose_fromRows, fromCols_mul_fromRows]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  · rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  · rw [hA]
    exact isUnit_det_of_right_inverse A_mul_B
  · rw [hA, hA']
    unfold OMA.S_mo_116019.cond
    rw [inv_eq_right_inv A_mul_B, inv_eq_right_inv A'_mul_B']
    have h1 : ‖A‖ * ‖B‖ ≤ 7 * 3 := mul_le_mul norm_A norm_B (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul norm_A' norm_B' (by norm_num) (sq_nonneg ‖A'‖)
    refine lt_of_le_of_lt h1 (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_)
    rw [mul_pow]
    linarith

end MO116019

theorem OMA.solution : type_of% @OMA.S_mo_116019.main :=
  ⟨MO116019.part1, fun m k A₀ A₁ Q R hm hS => MO116019.part2 m k A₀ A₁ Q R hm hS⟩
