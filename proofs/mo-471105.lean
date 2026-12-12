import OMAStatements.S_mo_471105
import Mathlib

/-!
False: `ℚ_[p]` is a complete nontrivially normed field, so its cardinality is at least the
continuum (`continuum_le_cardinal_of_nontriviallyNormedField`), while a surjection from `ℕ`
would make it countable.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471105.main) := by
  rintro ⟨p, _, g, hg⟩
  have : Countable ℚ_[p] := hg.countable
  exact absurd ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
    Cardinal.mk_le_aleph0) (not_le.mpr Cardinal.aleph0_lt_continuum)
