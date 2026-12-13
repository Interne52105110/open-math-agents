import OMAStatements.S_mo_245458
import Mathlib

/-!
Compactness gives a minimizer. Both points of the pair at distance
one from the origin minimize the distance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  refine ⟨fun _ _ _ h hn x _ => h.exists_infDist_eq_dist hn x, ?_⟩
  let K : Set ℝ := {-1, 1}
  have hc : IsCompact K := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  have hn : K.Nonempty := ⟨1, by simp [K]⟩
  obtain ⟨z, hz, he⟩ := hc.exists_infDist_eq_dist hn 0
  have hd : Metric.infDist 0 K = 1 := by
    rw [he]
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num [Real.dist_eq]
  refine ⟨K, 0, hc, hn, by norm_num [K], -1, by simp [K], 1, by simp [K], ?_⟩
  rw [hd]
  norm_num [Real.dist_eq]
