import OMAStatements.S_mo_495086
import Mathlib

/-!
At level one every pair of integer entries is congruent.
The required noncongruence witness therefore cannot exist.
-/

open OMA.S_mo_495086 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495086.main) := by
  rintro ⟨D, _⟩
  obtain ⟨γ, _, h⟩ := D.noncong 1 Nat.one_pos
  apply h
  intro i j
  simp [Int.ModEq]
