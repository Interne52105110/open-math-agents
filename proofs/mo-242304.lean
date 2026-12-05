import OMAStatements.S_mo_242304
import Mathlib

/-!
The rows give an injection Fin m → (Fin n → Bool), so m ≤ 2 ^ n by counting; the columns give
an injection Fin n → (Fin m → Bool), so n ≤ 2 ^ m.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M h1 h2
  have a := Fintype.card_le_of_injective M h1
  have b := Fintype.card_le_of_injective _ h2
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at a b
  exact ⟨a, b⟩
