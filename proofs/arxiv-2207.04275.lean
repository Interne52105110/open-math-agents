import OMAStatements.S_arxiv_2207_04275
import Mathlib

/-!
Split on the seven characters and expand the sum over the seven branch indices. Each sign
condition is a closed Boolean term, so the sum is definitionally the sum of the selected
branch classes, written out with `show`; `abel` then checks each identity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_04275.main := by
  intro A _ l e₁ e₂ χ
  rw [Fin.sum_univ_seven]
  fin_cases χ
  · show (0 : A) + 0 + (l - e₂ + e₁) + 0 + (l + (l - e₁)) + 0 + (l - e₂) = 2 • (l - e₂ + l)
    abel
  · show 0 + 2 • (l - e₁) + (l - e₂ + e₁) + 0 + 0 + (l + (l - e₁)) + (l - e₂)
      = 2 • (l - e₁ + (l - e₂) + l)
    abel
  · show (0 : A) + 2 • (l - e₁) + 0 + 0 + (l + (l - e₁)) + (l + (l - e₁)) + 0
      = 2 • (2 • (l - e₁) + l)
    abel
  · show 0 + 0 + 0 + (l - e₂) + (l + (l - e₁)) + (l + (l - e₁)) + (l - e₂)
      = 2 • (l - e₁ + (l - e₂) + l)
    abel
  · show (0 : A) + 0 + (l - e₂ + e₁) + (l - e₂) + 0 + (l + (l - e₁)) + 0 = 2 • (l - e₂ + l)
    abel
  · show 0 + 2 • (l - e₁) + (l - e₂ + e₁) + (l - e₂) + (l + (l - e₁)) + 0 + 0
      = 2 • (l - e₁ + (l - e₂) + l)
    abel
  · show (0 : A) + 2 • (l - e₁) + 0 + (l - e₂) + 0 + 0 + (l - e₂) = 2 • (l - e₁ + (l - e₂))
    abel
