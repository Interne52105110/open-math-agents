import OMAStatements.S_mo_51408
import Mathlib

/-!
The statement is false as formalised: for `a = -1` any witness `p` would satisfy both
`0 ≤ p 0` (as `0 ∈ [0,1]`) and `p 0 = -1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51408.main) := by
  intro h
  obtain ⟨p, hp, -, -, h0, -⟩ := h (-1) 0
  have := hp 0 (Set.left_mem_Icc.mpr zero_le_one)
  linarith
