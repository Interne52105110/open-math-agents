import OMAStatements.S_mo_372983
import Mathlib

/-!
The statement fails for the word `f₀ f₁ f₀` (three lowering letters of colours 0, 1, 0).
In the crystal: `(0, 2) ↦ (1, 2) ↦ (2, 2) ↦ none`. In the module:
`E₀₂ ↦ E₁₂ ↦ E₂₂ - E₁₁ ↦ E₁₀`, which is not zero (its entry `(1, 0)` is `1`).
Both facts are finite computations.
-/

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro H
  have h := H [((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
    (by decide +kernel)
  have h2 : OMA.S_mo_372983.lieWord
      [((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)] 1 0 = 0 :=
    congrFun (congrFun h 1) 0
  exact absurd h2 (by decide +kernel)
