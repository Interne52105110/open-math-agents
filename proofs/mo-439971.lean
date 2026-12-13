import OMAStatements.S_mo_439971
import Mathlib

/-!
Partition by the finite stem and intersect finitely many reservoirs. The stem map is then injective on any antichain.
-/

open OMA.S_mo_439971 in
theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  classical
  intro F
  have centered : ∀ i : Finset ℕ, ∀ A : Finset (Mathias F), (∀ p ∈ A, p.stem = i) →
      ∃ q : Mathias F, ∀ p ∈ A, mathiasLe q p := by
    intro i A ha
    by_cases h : A.Nonempty
    · obtain ⟨p, hp⟩ := h
      refine ⟨⟨i, ⋂ r ∈ A, r.reservoir,
        (Filter.biInter_mem A.finite_toSet).mpr (fun r _ => r.mem_filter), ?_⟩, ?_⟩
      · intro x hx y hy
        exact p.above x (by rwa [ha p hp]) y (Set.mem_iInter₂.mp hy p hp)
      · intro r hr
        refine ⟨Finset.subset_of_eq (ha r hr), fun _ hy => Set.mem_iInter₂.mp hy r hr, ?_⟩
        intro x hx hn
        exact (hn (by rw [ha r hr]; exact hx)).elim
    · exact ⟨⟨∅, Set.univ, Filter.univ_mem, by simp⟩, fun p hp => (h ⟨p,hp⟩).elim⟩
  refine ⟨⟨Finset ℕ, inferInstance, fun i => {p | p.stem = i}, fun p => ⟨p.stem,rfl⟩,
    centered⟩, ?_⟩
  intro S hs
  refine Set.countable_of_injective_of_countable_image (f := Mathias.stem) ?_ (Set.to_countable _)
  intro p hp q hq he
  by_contra hn
  obtain ⟨r, hr⟩ := centered q.stem {p,q} (by simp [he])
  exact hs p hp q hq hn ⟨r, hr p (by simp), hr q (by simp)⟩
