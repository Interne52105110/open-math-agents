import OMAStatements.S_mo_506150
import Mathlib

/-!
By definition a facet is a proper face that is maximal for inclusion among proper faces, so two
facets with `s ⊆ t` are equal: the facets form an antichain of subsets of `Fin n`. Sperner's
theorem bounds the size of such an antichain by `n.choose (n / 2)`.
-/

open OMA.S_mo_506150 in
theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  classical
  have h : IsAntichain (· ⊆ ·) (↑(facets v) : Set (Finset (Fin n))) := by
    intro s hs t ht hne hst
    have hs' : s ∈ facets v := Finset.mem_coe.mp hs
    have ht' : t ∈ facets v := Finset.mem_coe.mp ht
    unfold OMA.S_mo_506150.facets at hs' ht'
    exact hne ((Finset.mem_filter.mp hs').2.2 t (Finset.mem_filter.mp ht').2.1 hst)
  have h2 := h.sperner
  rw [Fintype.card_fin] at h2
  exact h2
