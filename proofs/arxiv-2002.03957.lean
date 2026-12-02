import OMAStatements.S_arxiv_2002_03957
import Mathlib

/-!
All four counts are finite computations: the faces are 2- and 3-subsets of a 5-set
(C(5,2) = C(5,3) = 10), and the interior points are the positive compositions of 5 into
2 parts (4 of them) and into 3 parts (6 of them). The kernel checks each by enumeration.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03957.main := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
