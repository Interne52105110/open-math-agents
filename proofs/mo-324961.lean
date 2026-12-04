import OMAStatements.S_mo_324961
import Mathlib

/-! The statement is false. Naturality on scalars always holds, since both sides are `(a * t, 0)`.
For `c = 0`, `k = 1`, `t = 1` the lifted square fails at `x = (0, 1)`: one side is `(0, 1)`, the
other `(0, 0)`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324961.main) := by
  intro h
  have hn : OMA.S_mo_324961.NaturalOnH0 0 1 1 := by
    intro a
    simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar]
  obtain ⟨s, hs, hx⟩ := h 0 1 1 hn
  subst hs
  have h1 := hx (0, 1)
  simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar] at h1
