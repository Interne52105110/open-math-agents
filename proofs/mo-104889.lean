import OMAStatements.S_mo_104889
import Mathlib

/-!
Substitute both triples into the cubic and collect powers of n.
All terms of degree at least two cancel.
-/

open OMA.S_mo_104889 in
theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  unfold Q
  constructor <;> ring
