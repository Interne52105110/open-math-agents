import OMAStatements.S_mo_432785
import Mathlib

/-!
Diagonalise the weighted average `M = w P + (1 - w) Q` by an orthogonal matrix and sort the
eigenvalues decreasingly. For a projection `S` of rank `k` the cost equals a constant plus
`k - 2 * tr (M S)`, and `tr (M S) = ∑ λᵢ tᵢ` where `tᵢ ∈ [0, 1]` are the diagonal entries of
`Uᵀ S U`, summing to `k`. This is at most the sum of the `k` largest eigenvalues, which is the
value reached by the projection onto the `k` leading eigenvectors (Ky Fan).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_432785.main := by
  intro n k a b P Q w hkn hw0 hw1 hP hQ
  obtain ⟨hP1, hP2, hP3⟩ := hP
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
  -- trace of an idempotent matrix is its rank
  have trace_proj : ∀ S : Matrix (Fin n) (Fin n) ℝ, S * S = S → S.trace = (S.rank : ℝ) := by
    intro S hS
    have he : IsIdempotentElem (Matrix.toLin' S) := by
      show Matrix.toLin' S * Matrix.toLin' S = Matrix.toLin' S
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hS]
    rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ he).trace]
    rfl
  -- diagonal entries of a symmetric idempotent matrix
  have diag_sq : ∀ T : Matrix (Fin n) (Fin n) ℝ, Tᵀ = T → T * T = T →
      ∀ i, T i i = ∑ j, T i j ^ 2 := by
    intro T h1 h2 i
    conv_lhs => rw [← h2]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show T j i = T i j from congrFun (congrFun h1 i) j, sq]
  have diag_bd : ∀ T : Matrix (Fin n) (Fin n) ℝ, Tᵀ = T → T * T = T →
      ∀ i, 0 ≤ T i i ∧ T i i ≤ 1 := by
    intro T h1 h2 i
    have h := diag_sq T h1 h2 i
    have h0 : 0 ≤ T i i := by
      rw [h]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hle : T i i ^ 2 ≤ T i i := by
      conv_rhs => rw [h]
      exact Finset.single_le_sum (f := fun j => T i j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact ⟨h0, by nlinarith⟩
  have frob : ∀ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S → S * S = S →
      ∑ i, ∑ j, S i j ^ 2 = S.trace := by
    intro S h1 h2
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl (fun i _ => (diag_sq S h1 h2 i).symm)
  -- the averaged matrix
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = w • P + (1 - w) • Q := ⟨_, rfl⟩
  rw [← hMdef]
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hMdef,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hP1, hQ1]
  obtain ⟨V, μ, hV1, hVD⟩ : ∃ (V : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
      Vᵀ * V = 1 ∧ Vᵀ * M * V = Matrix.diagonal μ := by
    refine ⟨(hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hM.eigenvalues, ?_, ?_⟩
    · have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · have h := hM.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [Matrix.star_eq_conjTranspose] using h
  obtain ⟨σ, hanti⟩ : ∃ σ : Equiv.Perm (Fin n), Antitone (μ ∘ σ) := by
    refine ⟨Tuple.sort (fun i => -μ i), fun x y hxy => ?_⟩
    have := Tuple.monotone_sort (fun i => -μ i) hxy
    simp only [Function.comp_apply] at this ⊢
    linarith
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = V.submatrix id σ := ⟨_, rfl⟩
  have hUU : Uᵀ * U = 1 := by
    have : Uᵀ * U = (Vᵀ * V).submatrix σ σ := by
      subst hUdef
      ext i j
      rfl
    rw [this, hV1, Matrix.submatrix_one_equiv]
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hUU
  have hUD : Uᵀ * M * U = Matrix.diagonal (μ ∘ σ) := by
    have : Uᵀ * M * U = (Vᵀ * M * V).submatrix σ σ := by
      subst hUdef
      ext i j
      rfl
    rw [this, hVD, Matrix.submatrix_diagonal_equiv]
  set dk : Fin n → ℝ := fun i => if i.val < k then 1 else 0 with hdk
  refine ⟨U, μ ∘ σ, hUU, hUU', hanti, hUD, ?_⟩
  intro R
  have hRdef : R = U * Matrix.diagonal dk * Uᵀ := rfl
  have hdk2 : Matrix.diagonal dk * Matrix.diagonal dk = Matrix.diagonal dk := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [hdk]
    split_ifs <;> norm_num
  have hRsym : Rᵀ = R := by
    rw [hRdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hRidem : R * R = R := by
    rw [hRdef, show U * Matrix.diagonal dk * Uᵀ * (U * Matrix.diagonal dk * Uᵀ)
        = U * (Matrix.diagonal dk * (Uᵀ * U) * Matrix.diagonal dk) * Uᵀ by
          simp only [Matrix.mul_assoc], hUU, Matrix.mul_one, hdk2]
  have hRrank : R.rank = k := by
    rw [hRdef, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hUU'),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hUU),
      Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (p := fun i => dk i ≠ 0)
      (q := fun i : Fin n => (i : ℕ) < k) (fun i => by simp [hdk]))).trans
      (Fintype.card_fin_lt_of_le hkn)
  have hMU : M = U * Matrix.diagonal (μ ∘ σ) * Uᵀ := by
    rw [← hUD, show U * (Uᵀ * M * U) * Uᵀ = (U * Uᵀ) * M * (U * Uᵀ) by
      simp only [Matrix.mul_assoc], hUU', Matrix.one_mul, Matrix.mul_one]
  have FX : ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = X →
      ∑ i, ∑ j, M i j * X i j = ∑ i, (μ ∘ σ) i * (Uᵀ * X * U) i i := by
    intro X hX
    have h1 : ∑ i, ∑ j, M i j * X i j = (M * X).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [show X j i = X i j from congrFun (congrFun hX i) j]
    have h2 : (U * Matrix.diagonal (μ ∘ σ) * Uᵀ * X).trace
        = (Matrix.diagonal (μ ∘ σ) * (Uᵀ * X * U)).trace := by
      rw [show U * Matrix.diagonal (μ ∘ σ) * Uᵀ * X = U * (Matrix.diagonal (μ ∘ σ) * Uᵀ * X) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, hMU, h2]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  have key : ∀ X : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_432785.cost P Q w X =
      ∑ i, ∑ j, (w * P i j ^ 2 + (1 - w) * Q i j ^ 2) + ∑ i, ∑ j, X i j ^ 2
        - 2 * ∑ i, ∑ j, M i j * X i j := by
    intro X
    simp only [OMA.S_mo_432785.cost, OMA.S_mo_432785.sqDistance, hMdef, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have conj : ∀ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S → S * S = S →
      (Uᵀ * S * U)ᵀ = Uᵀ * S * U ∧ (Uᵀ * S * U) * (Uᵀ * S * U) = Uᵀ * S * U ∧
      (Uᵀ * S * U).trace = S.trace := by
    intro S h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1,
        Matrix.mul_assoc]
    · rw [show Uᵀ * S * U * (Uᵀ * S * U) = Uᵀ * (S * (U * Uᵀ) * S) * U by
        simp only [Matrix.mul_assoc], hUU', Matrix.mul_one, h2]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have KF : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) → ∑ i, t i = k →
      ∑ i, (μ ∘ σ) i * t i ≤ ∑ i, (μ ∘ σ) i * dk i := by
    intro t ht hsum
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i : Fin n,
        ((i : ℕ) < k → c ≤ (μ ∘ σ) i) ∧ (k ≤ (i : ℕ) → (μ ∘ σ) i ≤ c) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact ⟨0, fun i => i.elim0⟩
      · refine ⟨(μ ∘ σ) ⟨k - 1, by omega⟩, fun i => ⟨fun hi => hanti ?_, fun hi => hanti ?_⟩⟩
        · rw [Fin.le_iff_val_le_val]
          exact Nat.le_sub_one_of_lt hi
        · rw [Fin.le_iff_val_le_val]
          exact le_trans (Nat.sub_le k 1) hi
    have hdsum : ∑ i, dk i = k := by
      simp only [hdk]
      rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hkn]
    have hterm : ∀ i, 0 ≤ ((μ ∘ σ) i - c) * (dk i - t i) := by
      intro i
      obtain ⟨h1, h2⟩ := hc i
      obtain ⟨t0, t1⟩ := ht i
      simp only [hdk]
      split_ifs with hi
      · exact mul_nonneg (by linarith [h1 hi]) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h2 (by omega)]) (by linarith)
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hexp : ∑ i, ((μ ∘ σ) i - c) * (dk i - t i)
        = (∑ i, (μ ∘ σ) i * dk i - ∑ i, (μ ∘ σ) i * t i) - c * (∑ i, dk i - ∑ i, t i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hexp, hdsum, hsum] at hs
    linarith
  have hdiagR : Uᵀ * R * U = Matrix.diagonal dk := by
    rw [hRdef, show Uᵀ * (U * Matrix.diagonal dk * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal dk * (Uᵀ * U) by simp only [Matrix.mul_assoc], hUU,
      Matrix.one_mul, Matrix.mul_one]
  have hfrobR : ∑ i, ∑ j, R i j ^ 2 = k := by
    rw [frob R hRsym hRidem, trace_proj R hRidem, hRrank]
  have FR : ∑ i, ∑ j, M i j * R i j = ∑ i, (μ ∘ σ) i * dk i := by
    rw [FX R hRsym, hdiagR]
    simp only [Matrix.diagonal_apply_eq]
  refine ⟨⟨hRsym, hRidem, hRrank⟩, fun S hS => ?_⟩
  obtain ⟨hS1, hS2, hS3⟩ := hS
  have hfrobS : ∑ i, ∑ j, S i j ^ 2 = k := by
    rw [frob S hS1 hS2, trace_proj S hS2, hS3]
  obtain ⟨hT1, hT2, hT3⟩ := conj S hS1 hS2
  have htr : (Uᵀ * S * U).trace = k := by
    rw [hT3, trace_proj S hS2, hS3]
  have FS : ∑ i, ∑ j, M i j * S i j ≤ ∑ i, (μ ∘ σ) i * dk i := by
    rw [FX S hS1]
    exact KF (fun i => (Uᵀ * S * U) i i) (fun i => diag_bd _ hT1 hT2 i) htr
  rw [key R, key S]
  linarith
