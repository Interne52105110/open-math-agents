import OMAStatements.S_mo_234713
import Mathlib

/-!
Every element of the given set occurs among the roots of the nonzero polynomial.
Removing multiplicities cannot increase the number of roots.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234713.main := by
  intro K _ p
  classical
  refine ⟨p.card_roots', fun s hs hp => ?_⟩
  have h : s ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hs x hx))
  exact (Finset.card_le_card h).trans (p.roots.toFinset_card_le.trans p.card_roots')
