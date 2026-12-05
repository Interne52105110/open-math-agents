import OMAStatements.S_mo_416768
import Mathlib

/-!
Disproof. The universal property applied to the trivial representation of G in the unitaries of ℂ
gives a star algebra map A → ℂ, i.e. a character of A. Pure infiniteness as formalised forbids
characters, so no such A exists.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, _, _, -, ⟨hni, -⟩, u, hu⟩
  obtain ⟨φ, -, -⟩ := hu ℂ 1
  exact hni ⟨φ⟩
