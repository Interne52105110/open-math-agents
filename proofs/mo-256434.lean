import OMAStatements.S_mo_256434
import Mathlib

/-!
The bordered determinant is linear in the border vector b. Indeed, for the extended border,
the matrix A + L b R is the block matrix [[1, b R], [-(L T), A]], whose determinant is
det (A + L (T b) R) by the Schur complement with identity corner. So value (extend T B) b =
value B (T b), and by induction on the list of letters value (blocks xs) b = ∑ b_u P_xs(u),
the base case being a 1 × 1 determinant. Taking b the indicator of the inner shape gives both
claims.
-/

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro F _ q t outer inner
  have hext : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι F)
      (B : OMA.S_mo_256434.Border ι F) (b : Matrix ι Unit F),
      (OMA.S_mo_256434.extend T B).value b = B.value (T * b) := by
    intro ι _ _ T B b
    obtain ⟨idx, ft, de, A, L, R⟩ := B
    have hL : (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).L =
        Matrix.fromRows (1 : Matrix ι ι F) 0 := by
      ext i j
      rcases i with a | a <;> rfl
    have hR : (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).R =
        Matrix.fromCols (0 : Matrix Unit ι F) R := by
      ext i j
      rcases j with a | a <;> rfl
    have hM : (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).A +
        (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).L * b *
          (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).R =
        Matrix.fromBlocks 1 (b * R) (-(L * T)) A := by
      rw [hL, hR]
      show Matrix.fromBlocks 1 0 (-(L * T)) A + Matrix.fromRows 1 0 * b * Matrix.fromCols 0 R = _
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    show @Matrix.det (ι ⊕ idx) _ _ F _
        ((OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).A +
          (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).L * b *
            (OMA.S_mo_256434.extend T ⟨idx, ft, de, A, L, R⟩).R) =
      @Matrix.det idx _ _ F _ (A + L * (T * b) * R)
    rw [hM, Matrix.det_fromBlocks_one₁₁]
    congr 1
    rw [Matrix.neg_mul, sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  have key : ∀ (xs : List F) (b : Matrix (OMA.S_mo_256434.Shape outer) Unit F),
      (OMA.S_mo_256434.blocks outer q t xs).value b =
        ∑ u, b u () * OMA.S_mo_256434.skewP q t xs u := by
    intro xs
    induction xs with
    | nil =>
      intro b
      rw [OMA.S_mo_256434.blocks, OMA.S_mo_256434.Border.value]
      dsimp only
      rw [zero_add, Matrix.mul_one, Matrix.det_unique, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Matrix.of_apply, OMA.S_mo_256434.skewP]
      exact mul_comm _ _
    | cons x xs ih =>
      intro b
      rw [OMA.S_mo_256434.blocks, hext, ih]
      simp only [Matrix.mul_apply, Matrix.of_apply, OMA.S_mo_256434.skewP, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hf : ∀ xs : List F, OMA.S_mo_256434.skewP q t xs inner =
      OMA.S_mo_256434.formula q t xs inner := by
    intro xs
    rw [OMA.S_mo_256434.formula, key,
      Finset.sum_eq_single inner
        (fun u _ hu => by rw [Matrix.of_apply, if_neg hu, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      Matrix.of_apply, if_pos rfl, one_mul]
  exact ⟨fun xs => hf xs, fun _ => hf _⟩
