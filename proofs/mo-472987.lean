import OMAStatements.S_mo_472987
import Mathlib

/-!
Every map into an indiscrete space is continuous, which gives the first two parts (the factor
through the identity is the map itself). For the last part, the topology induced by the identity
from the indiscrete topology is the indiscrete topology, in which the singleton of `true` is not
open, whereas it is open in the discrete topology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top, fun Y f _ => ⟨f, ⟨continuous_top, rfl⟩, fun g hg => hg.2⟩, ?_⟩
  intro h
  rw [@induced_id Bool ⊤] at h
  have h1 : @IsOpen Bool ⊥ ({true} : Set Bool) := @isOpen_discrete Bool ⊥ ⟨rfl⟩ {true}
  rw [← h] at h1
  rcases (TopologicalSpace.isOpen_top_iff _).mp h1 with h2 | h2
  · exact Set.singleton_ne_empty true h2
  · have h3 : false ∈ ({true} : Set Bool) := by
      rw [h2]
      exact Set.mem_univ false
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h3)
