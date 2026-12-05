import OMAStatements.S_mo_187176
import Mathlib

/-!
The statement is false for X = Empty: it is homeomorphic to Bool → Empty, so the hypothesis holds.
Any A with Empty ≃ₜ (J → A) is empty (a point a of A gives the constant map J → A), and then
A ≃ₜ (Bool → Empty), a nontrivial power decomposition of A.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro H
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hn⟩ :=
    H Empty ⟨Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
  have hA : IsEmpty A := ⟨fun a => (e.symm (fun _ => a)).elim⟩
  exact hn ⟨Empty, inferInstance, Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
