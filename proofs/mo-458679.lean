import OMAStatements.S_mo_458679
import Mathlib

/-!
The statement is a finite check (partitions of n ≤ 7, residues r ≤ n, tableaux with at most
8 cells); all the quantifiers are bounded and decidable, so the kernel evaluates it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  decide +kernel
