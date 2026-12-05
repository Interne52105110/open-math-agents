import OMAStatements.S_mo_238476
import Mathlib

/-!
The set of triples whose third vector has vanishing coordinate 2 is closed and contains the
incidence set (a combination of two vectors with vanishing coordinate 2), so it contains its closure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  have hS : IsClosed {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V |
      p.2.2 2 = 0} :=
    isClosed_eq ((continuous_apply 2).comp (continuous_snd.comp continuous_snd)) continuous_const
  have hsub : OMA.S_mo_238476.incidence ⊆
      {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V | p.2.2 2 = 0} := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h3
    show p.2.2 2 = 0
    rw [← hab]
    simp [h1, h2]
  exact ⟨fun p hp => closure_minimal hsub hS hp, ⟨fun _ => 1, by simp⟩⟩
