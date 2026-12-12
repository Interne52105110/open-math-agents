import OMAStatements.S_mo_324403
import Mathlib

/-!
The triangle inequality gives the lower bound. Normalize the point to attain it, choosing any unit vector at zero.
-/

open Metric NormedSpace in
theorem OMA.solution : type_of% @OMA.S_mo_324403.main := by
  intro E _ _ _ x hx
  have hs : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  apply le_antisymm
  · by_cases h : x = 0
    · obtain ⟨y, hy⟩ := hs
      subst x
      refine (infDist_le_dist_of_mem hy).trans ?_
      rw [dist_comm, mem_sphere.mp hy, norm_zero, sub_zero]
    have hn := norm_normalize h
    have hy : normalize x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere, dist_zero_right, hn]
    refine (infDist_le_dist_of_mem hy).trans ?_
    have e : normalize x - x = (1 - ‖x‖) • normalize x := by
      rw [sub_smul, one_smul, norm_smul_normalize]
    rw [dist_comm, dist_eq_norm, e, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hx)]
  · apply (le_infDist hs).mpr
    intro y hy
    have h := dist_triangle y x 0
    rw [mem_sphere.mp hy, dist_zero_right, dist_comm y x] at h
    linarith
