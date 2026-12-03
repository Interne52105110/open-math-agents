import OMAStatements.S_arxiv_2205_11167
import Mathlib

/-!
Use the sphere with centre `(2, 0, 0)` and fourth power of the radius `4`, translated by the
integer `k` nearest to `(x - 2) / 2`. Then `|x - 2 * k - 2| ≤ 1`, so the fourth power of this
number is at most `1`, whereas the exterior condition would require it to be at least `4`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  have hk := h (round ((x - 2) / 2)) ⟨2, 0, 0, 4⟩
    (by simp [OMA.S_arxiv_2205_11167.spinalSpheres])
  simp only [OMA.S_arxiv_2205_11167.SpinalSphere.Exterior] at hk
  obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_sub_round ((x - 2) / 2))
  have h1 : -1 ≤ x - 2 * (round ((x - 2) / 2) : ℝ) - 2 := by linarith
  have h2 : x - 2 * (round ((x - 2) / 2) : ℝ) - 2 ≤ 1 := by linarith
  have h3 : (x - 2 * (round ((x - 2) / 2) : ℝ) - 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  have h4 : ((x - 2 * (round ((x - 2) / 2) : ℝ) - 2) ^ 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (x - 2 * (round ((x - 2) / 2) : ℝ) - 2))
      (sub_nonneg.mpr h3)]
  linarith
