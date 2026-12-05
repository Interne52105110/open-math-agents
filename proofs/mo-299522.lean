import OMAStatements.S_mo_299522
import Mathlib

/-!
A symmetric loopless Bool matrix on Fin 3 is determined by its three edge bits.
Rewrite E as the matrix built from E 0 1, E 0 2, E 1 2 and check the eight cases by decide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hd hs
  have key : ∀ a b c : Bool,
      (∀ i, OMA.S_mo_299522.triangles
        (fun i j => ![![false, a, b], ![a, false, c], ![b, c, false]] i j) i = 0) ∨
      (∀ i, OMA.S_mo_299522.triangles
        (fun i j => ![![false, a, b], ![a, false, c], ![b, c, false]] i j) i = 1) := by
    decide +kernel
  have hE : E = fun i j =>
      ![![false, E 0 1, E 0 2], ![E 0 1, false, E 1 2], ![E 0 2, E 1 2, false]] i j := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [hd, hs 1 0, hs 2 0, hs 2 1]
  rw [hE]
  exact key _ _ _
