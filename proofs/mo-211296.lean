import OMAStatements.S_mo_211296
import Mathlib

/-!
Use the Euclidean distance formula and the quadratic cosine bound.
On the diagonal the half-angle identity reduces the limit to continuity of sinc.
-/

open OMA.S_mo_211296 Real Filter in
theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  have hd (t s : ℝ) : dist3 (F t s) (G t s) =
      √((sin t * (1 - cos s)) ^ 2 + (sin s * (1 - cos t)) ^ 2) := by
    unfold dist3 normSq3 F G
    congr 1
    dsimp
    ring
  refine ⟨?_, ?_, ?_, hd, ?_, ?_⟩
  · intro t s
    simp only [normSq3,F,G]
    constructor
    · linear_combination cos s ^ 2 * sin_sq_add_cos_sq t + sin_sq_add_cos_sq s
    · linear_combination cos t ^ 2 * sin_sq_add_cos_sq s + sin_sq_add_cos_sq t
  · simp [F,G]
  · simp [F,G]
  · intro t s
    rw [hd]
    have hb (x y : ℝ) : |sin x * (1 - cos y)| ≤ |x| * (|y|^2 / 2) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (cos_le_one y)), sq_abs]
      exact mul_le_mul abs_sin_le_abs (by linarith [one_sub_sq_div_two_le_cos (x := y)])
        (sub_nonneg.mpr (cos_le_one y)) (abs_nonneg _)
    have htri (x y : ℝ) : √(x^2 + y^2) ≤ |x| + |y| := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]⟩
    refine (htri _ _).trans ((add_le_add (hb t s) (hb s t)).trans ?_)
    rw [abs_mul]
    exact le_of_eq (by ring)
  · let f := fun x : ℝ => √((sinc x * sinc (x/2)^2)^2 / 2)
    have hc : Continuous f := by
      unfold f
      exact (((continuous_sinc.mul ((continuous_sinc.comp
        (continuous_id.div_const 2)).pow 2)).pow 2).div_const 2).sqrt
    have h0 : f 0 = 1 / √2 := by simp [f]
    rw [← h0]
    apply (hc.continuousWithinAt : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    have he : 1 - cos x = 2 * sin (x/2)^2 := by
      have h := cos_two_mul_eq_one_sub (x/2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith
    dsimp [f]
    rw [hd, he, sinc_of_ne_zero hx.ne', sinc_of_ne_zero (by positivity : x/2 ≠ 0)]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow _ (x^3), Real.sq_sqrt (by positivity)]
    field_simp
    ring
