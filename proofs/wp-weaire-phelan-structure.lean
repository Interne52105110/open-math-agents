import OMAStatements.S_wp_weaire_phelan_structure
import Mathlib

/-!
As formalised, the tessellation hypothesis asks that any two distinct subsets of space, whether or
not they are cells, have disjoint interiors. This fails for the whole space and the complement of
the origin, so the hypothesis can never hold and the statement is vacuously true.
-/

theorem OMA.solution : type_of% @OMA.S_wp_weaire_phelan_structure.main := by
  intro S hT _ _
  exfalso
  obtain ⟨hpw, -⟩ := hT
  have hne : (Set.univ : Set (ℝ × ℝ × ℝ)) ≠ {((0 : ℝ), (0 : ℝ), (0 : ℝ))}ᶜ := by
    intro h
    have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ (Set.univ : Set (ℝ × ℝ × ℝ)) := Set.mem_univ _
    rw [h] at h0
    exact h0 (Set.mem_singleton _)
  have h : interior (Set.univ : Set (ℝ × ℝ × ℝ)) ∩
      interior ({((0 : ℝ), (0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ × ℝ)) = ∅ := hpw hne
  rw [interior_univ, Set.univ_inter, isOpen_compl_singleton.interior_eq] at h
  have h1 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
      ({((0 : ℝ), (0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ × ℝ)) := by
    simp
  rw [h] at h1
  exact (Set.mem_empty_iff_false _).mp h1
