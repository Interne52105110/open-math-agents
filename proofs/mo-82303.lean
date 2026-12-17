import OMAStatements.S_mo_82303
import Mathlib

/-!
Factor every rescaled matrix as the balanced matrix times a diagonal.
Its largest column sum bounds each diagonal entry in norm, hence also
the row scaling needed to recover the inverse of the balanced matrix.
-/

open OMA.S_mo_82303 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T x y z t
  let v : Vec := ![x,y,z,t]
  let A := T * diagonal v
  let B := balanced T
  let d := factors T v
  have singular : A.det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0 := by
    simp [A, det_mul, det_diagonal, Finset.prod_eq_zero_iff]
  refine ⟨singular, fun h u => by rw [det_mul, h, zero_mul], ?_⟩
  intro h
  obtain ⟨ht, hv⟩ := not_or.mp (mt singular.mpr h)
  have hc (j) : 0 < columnSum T j := by
    by_contra! hn
    apply ht
    apply det_eq_zero_of_column_eq_zero j
    intro i
    exact norm_le_zero_iff.mp ((Finset.single_le_sum
      (f := fun k => ‖T k j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans hn)
  have hd (j) : d j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hc j).ne') (fun e => hv ⟨j,e⟩)
  have col (M : Mat) (w : Vec) (j) :
      columnSum (M * diagonal w) j = columnSum M j * ‖w j‖ := by
    simp [columnSum, Matrix.mul_diagonal, Finset.sum_mul]
  have hb (j) : columnSum B j = 1 := by
    unfold B balanced
    rw [col, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc j),
      mul_inv_cancel₀ (hc j).ne']
  have fact : B * diagonal d = A := by
    ext i j
    simp only [B, balanced, A, Matrix.mul_diagonal, d, factors, mul_assoc]
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hc j).ne')]
  have hB : B.det ≠ 0 := by
    intro e
    apply h
    change A.det = 0
    rw [← fact, det_mul, e, zero_mul]
  have rev : A * diagonal (fun j => (d j)⁻¹) = B := by
    rw [← fact]
    ext i j
    simp only [Matrix.mul_diagonal, mul_assoc, mul_inv_cancel₀ (hd j), mul_one]
  refine ⟨hd, hb, hB, ?_, ?_, ?_⟩
  · intro a b
    change A *ᵥ a = b ↔ B *ᵥ (diagonal d *ᵥ a) = b
    rw [mulVec_mulVec, fact]
  · intro a b
    change B *ᵥ a = b ↔ A *ᵥ (diagonal (fun j => (d j)⁻¹) *ᵥ a) = b
    rw [mulVec_mulVec, rev]
  intro u hu
  let w : Vec := fun j => d j * u j
  let M := A * diagonal u
  have hm : M = B * diagonal w := by
    unfold M
    rw [← fact]
    ext i j
    simp [Matrix.mul_diagonal, w, mul_assoc]
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, hm, det_mul, det_diagonal]
    exact mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hd i) (hu i))
  have hi : B⁻¹ = diagonal w * M⁻¹ := by
    calc
      _ = B⁻¹ * M * M⁻¹ := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hM, mul_one]
      _ = _ := by rw [hm, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mul]
  have bound (j) : ‖w j‖ ≤ normOne M := by
    have e : columnSum M j = ‖w j‖ := by rw [hm, col, hb, one_mul]
    exact e ▸ (Finset.le_sup' (columnSum M) (Finset.mem_univ j) :
      columnSum M j ≤ normOne M)
  have nb : normOne B = 1 := by simp [normOne, hb]
  change normOne B * normOne B⁻¹ ≤ normOne M * normOne M⁻¹
  rw [nb, one_mul, hi]
  apply Finset.sup'_le
  intro j _
  calc
    _ ≤ normOne M * columnSum M⁻¹ j := by
      unfold columnSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.diagonal_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.le_sup' (columnSum M⁻¹) (Finset.mem_univ j))
      ((norm_nonneg _).trans (bound 0))
