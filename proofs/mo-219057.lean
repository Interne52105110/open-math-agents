import OMAStatements.S_mo_219057
import Mathlib

/-!
Induction on the list of rows. For an empty list the scan returns `(true, 0)`. For `row :: rows`,
if `x` is in the half-space of `row` the scan continues and adds one to the count, otherwise it
stops with `(false, 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219057.main := by
  intro n rows x
  induction rows with
  | nil => exact ⟨⟨fun _ row hrow => (nomatch hrow), fun _ => rfl⟩, Nat.le_refl _⟩
  | cons row rows ih =>
    by_cases h : OMA.S_mo_219057.inHalfspace x row
    · have e : OMA.S_mo_219057.scan x (row :: rows)
          = ((OMA.S_mo_219057.scan x rows).1, (OMA.S_mo_219057.scan x rows).2 + 1) := by
        rw [OMA.S_mo_219057.scan, if_pos h]
      rw [e]
      refine ⟨?_, Nat.succ_le_succ ih.2⟩
      show (OMA.S_mo_219057.scan x rows).1 = true ↔ _
      rw [ih.1, List.forall_mem_cons]
      exact ⟨fun hr => ⟨h, hr⟩, fun hr => hr.2⟩
    · have e : OMA.S_mo_219057.scan x (row :: rows) = (false, 1) := by
        rw [OMA.S_mo_219057.scan, if_neg h]
      rw [e]
      exact ⟨⟨fun hf => absurd hf Bool.false_ne_true,
        fun hall => absurd (hall row (List.mem_cons.mpr (Or.inl rfl))) h⟩,
        Nat.succ_le_succ (Nat.zero_le _)⟩
