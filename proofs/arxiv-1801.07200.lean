import OMAStatements.S_arxiv_1801_07200
import Mathlib

/-!
Two integers have the same image in `ZMod e` exactly when `e` divides their difference. Here the
difference of `charge j - height j` and `charge i - height i` is
`(height i - height j) - (charge i - charge j)`, and being a multiple `m * e` of `e` is the wall
condition.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200.main := by
  intro n l e _ _ _ charge _ tableau k _ i j _
  unfold OMA.S_arxiv_1801_07200.onWall OMA.S_arxiv_1801_07200.addableResidue
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination hm⟩
