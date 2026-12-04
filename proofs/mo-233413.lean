import OMAStatements.S_mo_233413
import Mathlib

/-!
The interval is connected. A concatenation `mul p q` would satisfy
`mul p q (1 / 2) = p 1` (left half at `t = 1`) and `mul p q (1 / 2) = q 0` (right half at
`t = 0`), so `p 1 = q 0` for all paths; the constant paths at `0` and at `1` contradict this.
-/

open OMA.S_mo_233413 in
theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨Subtype.connectedSpace (isConnected_Icc zero_le_one), ?_⟩
  rintro ⟨mul, hmul⟩
  obtain ⟨a0, ha0⟩ : ∃ a : I, a.val = 0 := ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : I, a.val = 1 := ⟨⟨1, zero_le_one, le_refl 1⟩, rfl⟩
  have e : leftHalf a1 = rightHalf a0 := by
    refine Subtype.ext ?_
    show a1.val / 2 = (a0.val + 1) / 2
    rw [ha0, ha1, zero_add]
  have h1 : mul (ContinuousMap.const I a0) (ContinuousMap.const I a1) (leftHalf a1) = a0 :=
    (hmul _ _ a1).1
  have h2 : mul (ContinuousMap.const I a0) (ContinuousMap.const I a1) (rightHalf a0) = a1 :=
    (hmul _ _ a0).2
  rw [e, h2] at h1
  have h3 := congrArg Subtype.val h1
  rw [ha1, ha0] at h3
  exact one_ne_zero h3
