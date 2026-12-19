import OMAStatements.S_mo_90824
import Mathlib

/-!
For a convex quadrilateral the diagonal `p 0 p 2` cuts it into the triangles `p 0 p 1 p 2` and
`p 0 p 2 p 3`, both positively oriented, so the area is the sum of their areas and the largest
triangle has at least half the area. The unit square attains the ratio `1 / 2`.
-/

open OMA.S_mo_90824 in
theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  have ratio_ge : ∀ p : Fin 4 → ℝ × ℝ, IsConvexQuad p → 1 / 2 ≤ maxTri p / area4 p := by
    intro p hp
    obtain ⟨h1, _, h3, _⟩ := hp
    have e3 : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
      unfold cross
      ring
    have hA : area4 p = cross (p 0) (p 1) (p 2) / 2 + cross (p 0) (p 2) (p 3) / 2 := by
      unfold area4 cross
      ring
    have t1 : triArea (p 0) (p 1) (p 2) = cross (p 0) (p 1) (p 2) / 2 := by
      unfold triArea
      rw [abs_of_pos h1]
    have t2 : triArea (p 0) (p 2) (p 3) = cross (p 0) (p 2) (p 3) / 2 := by
      unfold triArea
      rw [abs_of_pos (e3 ▸ h3)]
    have hpos : 0 < area4 p := by
      rw [hA, e3]
      linarith
    have m1 : triArea (p 0) (p 1) (p 2) ≤ maxTri p :=
      (le_max_left _ _).trans (le_max_left _ _)
    have m2 : triArea (p 0) (p 2) (p 3) ≤ maxTri p :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [le_div_iff₀ hpos]
    rw [t1] at m1
    rw [t2] at m2
    rw [hA]
    linarith
  have sq_convex : IsConvexQuad ![((0 : ℝ), (0 : ℝ)), (1, 0), (1, 1), (0, 1)] := by
    unfold IsConvexQuad cross
    simp
  have sq_ratio' : ∀ p : Fin 4 → ℝ × ℝ, p 0 = (0, 0) → p 1 = (1, 0) → p 2 = (1, 1) →
      p 3 = (0, 1) → maxTri p / area4 p = 1 / 2 := by
    intro p h0 h1 h2 h3
    unfold maxTri triArea area4 cross
    rw [h0, h1, h2, h3]
    norm_num
  have sq_ratio : maxTri ![((0 : ℝ), (0 : ℝ)), (1, 0), (1, 1), (0, 1)] /
      area4 ![((0 : ℝ), (0 : ℝ)), (1, 0), (1, 1), (0, 1)] = 1 / 2 :=
    sq_ratio' _ rfl rfl rfl rfl
  have h : IsLeast {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ, IsConvexQuad p ∧ r = maxTri p / area4 p}
      (1 / 2) := by
    refine ⟨⟨_, sq_convex, sq_ratio.symm⟩, ?_⟩
    rintro r ⟨p, hp, rfl⟩
    exact ratio_ge p hp
  exact h.csInf_eq
