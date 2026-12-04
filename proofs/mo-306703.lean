import OMAStatements.S_mo_306703
import Mathlib

/-!
The three points are affinely independent, so they form a triangle whose circumsphere contains
them. Any sphere through them has its center in the affine span of the triangle (the whole plane),
so by uniqueness of the circumcenter and circumradius it equals the circumsphere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  have hind : AffineIndependent ℝ ![A, B, C] := affineIndependent_iff_not_collinear_set.mpr h
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hind⟩
  refine ⟨s.circumsphere, ⟨s.mem_circumsphere 0, s.mem_circumsphere 1, s.mem_circumsphere 2⟩,
    fun S hS => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hS
  rw [EuclideanGeometry.mem_sphere] at hA hB hC
  have htop : affineSpan ℝ (Set.range s.points) = ⊤ := s.span_eq_top (by simp)
  have hp : S.center ∈ affineSpan ℝ (Set.range s.points) := by
    rw [htop]
    exact AffineSubspace.mem_top _ _ _
  have hr : ∀ i, dist (s.points i) S.center = S.radius := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  exact EuclideanGeometry.Sphere.ext (s.eq_circumcenter_of_dist_eq hp hr)
    (s.eq_circumradius_of_dist_eq hp hr)
