import OMAStatements.S_mo_143728
import Mathlib

/-!
The statement fails for `R = ZMod 4`: the pairs `(a, b)` with `(a - b) ^ 2 = 0` are those with
`a - b ∈ {0, 2}`, so there are `8` of them, while the diagonal has `4` elements. An equivalence would make
the two cardinalities equal.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143728.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 4)
  have hc := Fintype.card_congr e
  have h1 : Fintype.card {p : ZMod 4 × ZMod 4 // (p.1 - p.2) ^ 2 = 0} = 8 := by decide +kernel
  have h2 : Fintype.card {p : ZMod 4 × ZMod 4 // p.1 = p.2} = 4 := by decide +kernel
  omega
