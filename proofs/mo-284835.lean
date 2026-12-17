import OMAStatements.S_mo_284835
import Mathlib

/-!
Take each bounded set to be the singleton of its index.
The index itself never belongs to its strict initial segment.
-/

open OMA.S_mo_284835 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284835.main) := by
  intro h
  obtain ⟨a, _, b, _, _, e⟩ := h (fun a => {a}) (fun _ => bddAbove_singleton)
    Set.univ ⟨isClosed_univ, fun a => by
      obtain ⟨b, hb⟩ := exists_gt a
      exact ⟨b, Set.mem_univ _, hb⟩⟩
  have ha : a ∈ ({b} : Set Ordinal) ∩ Set.Iio a := by rw [e]; exact Set.mem_singleton a
  exact lt_irrefl a ha.2
