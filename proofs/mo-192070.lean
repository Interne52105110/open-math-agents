import OMAStatements.S_mo_192070
import Mathlib

/-!
Take the metric induced from `M` on the finite set. A minimizing curve from `i` to `j` with
constant `L i j` gives, at its two end points, `dist i j = L i j`. The inclusion is an isometry
by definition, and the Hausdorff distance to the whole space is at most `ε` because every point
of `M` is within `ε` of a point of the set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_192070.main := by
  intro M _ _ S ε hε cover L hL
  refine ⟨inferInstance, fun i j => ?_, isometry_subtype_coe, ?_⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := hL i j
    have h := hγ ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
    rw [h0, h1] at h
    simp at h
    exact h
  · refine Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨s, Set.mem_univ _, by simp [hε.le]⟩
    · intro x _
      obtain ⟨s, hs⟩ := cover x
      exact ⟨s, ⟨s, rfl⟩, hs.le⟩
