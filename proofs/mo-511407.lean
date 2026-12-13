import OMAStatements.S_mo_511407
import Mathlib

/-!
The Leibniz rule gives associativity in the first component.
The two coordinate maps give exactness directly.
-/

open OMA.S_mo_511407 in
theorem OMA.solution : type_of% @OMA.S_mo_511407.main := by
  intro R _ N
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b
    apply Prod.ext <;> simp only [rightAct, Derivation.leibniz, smul_eq_mul] <;> ring
  · intro x
    simp [rightAct, Derivation.map_one_eq_zero]
  · intro x y a
    apply Prod.ext <;> simp [rightAct] <;> ring
  · intro x a b
    apply Prod.ext <;> simp [rightAct, map_add] <;> ring
  · intro a b x
    apply Prod.ext <;> simp [rightAct, leftAct] <;> ring
  · intro r a
    simp [leftAct, rightAct]
  · exact fun _ _ => ⟨rfl, rfl⟩
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun y => ⟨(0, y), rfl⟩
  · rintro ⟨a, b⟩
    simp [eq_comm]
