import OMAStatements.S_mo_428654
import Mathlib

/-!
Polarization recovers each coordinate. On a bounded ball the sums
of distances to the landmarks are bounded, so factoring differences
of squares controls the coordinate errors by the measured errors.
-/

open OMA.S_mo_428654 in
theorem OMA.solution : type_of% @OMA.S_mo_428654.main := by
  intro n
  have hn (i : Fin n) : ‖stdBasis i‖ = 1 := by
    unfold stdBasis
    rw [PiLp.norm_single, norm_one]
  have coord (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2 := by
    rw [dist_zero_right, dist_eq_norm, norm_sub_sq_real, hn]
    rw [stdBasis, EuclideanSpace.inner_single_right]
    simp
  refine ⟨coord, ?_, ?_⟩
  · intro x y h he
    ext i
    rw [coord x i, coord y i, h, he]
  intro R hR
  let B := 2 * (R+1)
  have hp : 0 < B := by unfold B; positivity
  refine ⟨(1 + n * B^2)⁻¹, by positivity, ?_⟩
  intro x y hx hy
  let D := (dist x 0 - dist y 0)^2 +
    ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i))^2
  have hD : 0 ≤ D := by unfold D; positivity
  have bound (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 1) :
      (dist x z ^ 2 - dist y z ^ 2)^2 ≤ B^2 * (dist x z - dist y z)^2 := by
    have hh : dist x z + dist y z ≤ B := by
      rw [dist_eq_norm, dist_eq_norm]
      unfold B
      linarith [norm_sub_le x z, norm_sub_le y z]
    rw [sq_sub_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _)
  have each (i : Fin n) : (x i - y i)^2 ≤ B^2 * D := by
    have hi : (dist x (stdBasis i) - dist y (stdBasis i))^2 ≤
        ∑ j : Fin n, (dist x (stdBasis j) - dist y (stdBasis j))^2 :=
      Finset.single_le_sum (f := fun j => (dist x (stdBasis j) - dist y (stdBasis j))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h := mul_le_mul_of_nonneg_left hi (sq_nonneg B)
    have hz := bound 0 (by simp)
    have hb := bound (stdBasis i) (hn i).le
    rw [coord x i, coord y i]
    unfold D
    linarith only [hz, hb, h, sq_nonneg ((dist x 0^2 - dist y 0^2) +
      (dist x (stdBasis i)^2 - dist y (stdBasis i)^2)),
      sq_nonneg (dist x 0^2 - dist y 0^2), sq_nonneg (dist x (stdBasis i)^2 - dist y (stdBasis i)^2)]
  rw [inv_mul_le_iff₀ (by positivity : 0 < 1 + (n : ℝ) * B^2),
    dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin n, B^2 * D := Finset.sum_le_sum fun i _ => each i
    _ ≤ (1 + n * B^2) * D := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
