import OMAStatements.S_mo_352095
import Mathlib

/-!
Turn the filtered cardinality into nested sums over individual coordinates.
Check each of the two integer equalities separately for each grid size.
-/

open OMA.S_mo_352095 in
theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  simp only [labelled, Finset.card_filter, Finset.sum_product]
  interval_cases n <;> constructor <;> decide +kernel
