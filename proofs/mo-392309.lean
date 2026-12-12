import OMAStatements.S_mo_392309
import Mathlib

/-!
The finite geometric sum supplies both inverse identities. The zero scalar kills every element.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ a n h
  have l := mul_neg_geom_sum a n
  have r := geom_sum_mul_neg a n
  rw [h, sub_zero] at l r
  refine ⟨⟨⟨_, _, l, r⟩, rfl⟩, l, r, ?_⟩
  intro M _ _ m
  rw [h, zero_smul]
