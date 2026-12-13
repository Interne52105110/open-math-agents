import OMAStatements.S_mo_169066
import Mathlib

/-!
Compose extensions by testing membership in the intermediate stem. Equal stems admit the intersection reservoir, which is infinite by freeness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_169066.main := by
  refine ⟨fun p => ⟨Finset.Subset.refl _, Set.Subset.rfl, fun _ h hh => (hh h).elim⟩, ?_, ?_, ?_⟩
  · rintro p q r ⟨a,b,c⟩ ⟨d,e,f⟩
    refine ⟨Finset.Subset.trans d a, b.trans e, ?_⟩
    intro x hx hn
    by_cases h : x ∈ q.1.1
    · exact f x h hn
    · exact e (c x hx h)
  · rintro p q ⟨a,b,_⟩ ⟨c,d,_⟩
    exact Subtype.ext (Prod.ext (Finset.Subset.antisymm c a) (Set.Subset.antisymm b d))
  · intro U hu p q he hp hq
    have hm : p.1.2 ∩ q.1.2 ∈ U := Filter.inter_mem hp hq
    have hi : (p.1.2 ∩ q.1.2).Infinite := by
      intro hf
      obtain ⟨n, _, hn⟩ := Ultrafilter.eq_pure_of_finite_mem hf hm
      exact hu n (by rw [hn]; simp)
    refine ⟨⟨(p.1.1, p.1.2 ∩ q.1.2), hi, fun x hx y hy => p.2.2 x hx y hy.1⟩, hm,
      ⟨Finset.Subset.refl _, Set.inter_subset_left, fun _ h hn => (hn h).elim⟩,
      ?_, Set.inter_subset_right, ?_⟩
    · exact Finset.subset_of_eq he.symm
    · intro x hx hn
      exact (hn (Finset.subset_of_eq he hx)).elim
