import OMAStatements.S_mo_180297
import Mathlib

/-!
A finite check over the 27 labellings of the three arcs by elements of `ℤ/3ℤ`. In `ℤ/3ℤ` each
crossing relation says that the three colours sum to zero after doubling, so the colourings are
the nine labellings with `a + b + c = 0`: the three constant ones and the six with three
different colours.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180297.main := by
  decide +kernel
