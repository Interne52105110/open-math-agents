import OMAStatements.S_mo_215397
import Mathlib

/-!
A model witnessing independence satisfies every first-order consequence
of the enlarged theory by conservativity. Either proposed definition
would therefore force that model to satisfy global choice.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215397.main := by
  intro M S sat F T U a sub models entails cons indep
  have single : cons → indep →
      ¬ ∃ p ∈ F, ∀ m ∈ models T, sat m p ↔ sat m a := by
    rintro hc ⟨m, hm, hn⟩ ⟨p, hp, he⟩
    apply hn
    apply (he m (fun t ht => hm t (sub ht))).mp
    apply hc p hp _ m hm
    intro x hx
    exact (he x (fun t ht => hx t (Set.mem_insert_of_mem _ ht))).mpr
      (hx a (Set.mem_insert _ _))
  refine ⟨single, ?_, fun h i c => single c i h⟩
  rintro hc ⟨m, hm, hn⟩ ⟨P, hp, he⟩
  have h : m ∈ models (T ∪ P) := by
    intro p hmem
    rcases hmem with ht | hP
    · exact hm p (sub ht)
    · apply hc p (hp hP) _ m hm
      intro x hx
      rw [← he] at hx
      exact hx p (Or.inr hP)
  rw [he] at h
  exact hn (h a (Set.mem_insert _ _))
