import OMAStatements.S_arxiv_2610_27814
import Mathlib

/-!
Expanding, `companion z k r m s t = (z r - r^2) + (z m - 2 k r - r m / 2) t
+ ((z + r) s / 2 - k m / 2 - m^2 / 4) t^2`: the cubic and quartic terms cancel. With the two slopes
`mR`, `mL` of the statement, the first hypothesis says `mR - mL = -4 (k - l)` and the second says
`sR - sL = 6 (k - l) (1 / b - 1 / a)`. The difference of the two sides of the claim is then an
explicit combination of these two relations, which is what `linear_combination` checks.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rLeft r rRight z l k _ _ h1 h2 t
  unfold OMA.S_arxiv_2610_27814.companion OMA.S_arxiv_2610_27814.cubic
  linear_combination
    (-2 * (t * (z - r / 2)
        - t ^ 2 * ((-(4 * r + 2 * rRight) / b) + ((2 * rLeft + 4 * r) / a)) / 4
        - t ^ 2 * (k + l) / 4)) * h1
    + (3 * t ^ 2 * (z + r)) * h2
