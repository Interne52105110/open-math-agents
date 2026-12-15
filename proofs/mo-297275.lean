import OMAStatements.S_mo_297275
import Mathlib

/-!
A single crossing on two strands meets the crossing condition.
Its exponent sum is one, so its square has nonzero exponent sum.
-/

open OMA.S_mo_297275 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have rel : ∀ r ∈ {r | BraidRel 1 r},
      FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    intro r hr
    change BraidRel 1 r at hr
    cases hr <;> omega
  have hc : CrossesOnce (n := 1) [(0, true)] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have e := h 1 _ hc
  simp only [braidOf, if_true, mul_one] at e
  have he := congrArg (PresentedGroup.toGroup rel) e
  rw [map_pow, PresentedGroup.toGroup.of] at he
  exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1) (he.trans (map_one (PresentedGroup.toGroup rel)))
