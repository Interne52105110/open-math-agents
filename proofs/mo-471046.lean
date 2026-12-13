import OMAStatements.S_mo_471046
import Mathlib

/-!
An order automorphism preserves successors and hence their complement. Cancel iterated successors to reduce a putative one-step shift to a prelimit.
-/

open Order in
theorem OMA.solution : type_of% @OMA.S_mo_471046.main := by
  intro α _ _ _ cover f
  have preserve (l : α) (hl : IsSuccPrelimit l) : IsSuccPrelimit (f l) := by
    by_contra hn
    obtain ⟨b, hb⟩ := not_isSuccPrelimit_iff_mem_range_succ.mp hn
    apply hl.succ_ne (f.symm b)
    rw [← f.symm.map_succ, hb, f.symm_apply_apply]
  have comm : Function.Commute f succ := f.map_succ
  constructor
  · intro l n hl
    exact ⟨f l, preserve l hl, comm.iterate_right n l⟩
  · intro x hx
    obtain ⟨l, n, hl, rfl⟩ := cover x
    rw [comm.iterate_right n l, (Function.Commute.refl succ).iterate_right n l] at hx
    exact (preserve l hl).succ_ne l ((succ_injective.iterate n) hx).symm