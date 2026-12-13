import OMAStatements.S_mo_435668
import Mathlib

/-!
The empty poset is ccc and admits no nonempty filter. Use the given small cardinal for the family of vacuously dense sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro h κ hκ hk
  obtain ⟨G, hG, _⟩ := h (Fin 0) (fun A _ => (Set.toFinite A).countable)
    ℕ (by rw [Cardinal.mk_nat]; exact hκ.trans_lt hk) (fun _ => Set.univ)
    (fun _ p => Fin.elim0 p)
  obtain ⟨p, _⟩ := hG.1
  exact Fin.elim0 p
