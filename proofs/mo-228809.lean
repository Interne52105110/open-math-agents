import OMAStatements.S_mo_228809
import Mathlib

/-!
Dominate each pure tensor series by a constant multiple of the summable weights. Its sum is bilinear, and the triangle inequality gives the finite sum bound.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_228809.main := by
  intro F E _ _ _ _ f g l a b hf hg hl
  let t (x : F) (y : E) (i : ℕ) := l i * f i x * g i y
  have bound (x : F) (y : E) (i : ℕ) :
      ‖t x y i‖ ≤ |l i| * (a * b * (‖x‖ * ‖y‖)) := by
    have ha := ((f i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg x))
    have hb := ((g i).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hg i) (norm_nonneg y))
    unfold t
    rw [norm_mul, norm_mul, Real.norm_eq_abs (l i)]
    calc
      _ ≤ |l i| * (a * ‖x‖) * (b * ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans ha))
      _ = _ := by ring
  have hs (x : F) (y : E) : Summable (t x y) :=
    (hl.mul_right _).of_norm_bounded (bound x y)
  let L : F →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∑' i, t x y i)
    (by
      intro x z y
      rw [← (hs x y).tsum_add (hs z y)]
      apply tsum_congr
      intro i
      simp [t, mul_add, add_mul])
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro i
      simp [t, mul_assoc, mul_left_comm])
    (by
      intro x y z
      rw [← (hs x y).tsum_add (hs x z)]
      apply tsum_congr
      intro i
      simp [t, mul_add])
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro i
      simp [t, mul_assoc, mul_left_comm])
  refine ⟨TensorProduct.lift L, fun x y => ⟨hs x y, rfl⟩, ?_⟩
  intro n x y
  rw [map_sum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change |∑' j, t (x i) (y i) j| ≤ _
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded (hl.hasSum.mul_right _) (bound (x i) (y i))).trans
    (le_of_eq (by ring))