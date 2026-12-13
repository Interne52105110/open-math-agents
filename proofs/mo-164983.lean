import OMAStatements.S_mo_164983
import Mathlib

/-!
For a group of order two squared, noncyclicity is equivalent to
exponent two. Together with the order this characterizes the Klein group.
-/

open OMA.S_mo_164983 in
theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  have e := not_isCyclic_iff_exponent_eq_prime (α := G) Nat.prime_two h
  constructor
  · exact or_iff_not_imp_left.mpr fun hn => ⟨h, e.mp hn⟩
  · exact fun ⟨hc, hk⟩ => e.mpr hk.exponent_two hc
