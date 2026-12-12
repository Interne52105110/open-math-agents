import OMAStatements.S_mo_363595
import Mathlib

/-!
The two inclusions express vanishing of the composite and triviality of the quotient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  apply forall_congr'
  intro n
  rw [← LinearMap.range_le_ker_iff, Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    exact ⟨h.ge, top_unique fun x _ => show x.val ∈ LinearMap.range (d n) from h.le x.property⟩
  · rintro ⟨h, e⟩
    refine le_antisymm ?_ h
    intro x hx
    exact (show (⟨x, hx⟩ : LinearMap.ker (d (n + 1))) ∈
      (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype from
        e.ge Submodule.mem_top)
