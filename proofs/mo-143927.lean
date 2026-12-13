import OMAStatements.S_mo_143927
import Mathlib

/-!
Evaluate the one-variable quadratic X² at one.
Its value cannot be the negative of an integer square.
-/

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 1 le_rfl (X 0 ^ 2) ⟨fun _ _ => 1, by simp [sq]⟩
  have he := congrArg (eval (fun _ : Fin 1 => (1 : ℤ))) ha
  simp at he
  nlinarith [sq_nonneg (a 0)]
