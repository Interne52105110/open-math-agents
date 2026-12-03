import OMAStatements.S_arxiv_2509_01602
import Mathlib

/-!
For `x y = 1` write `S = symTwo x y`. Then `(x + y)² = S + 1` and `symFour x y = S² - S - 1`.
Both identities then follow by expanding the squares in terms of `symTwo a b`, `symTwo c d`,
`symTwo e f` and the product `(c + d) (e + f)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R _ a b c d e f hab hcd hef
  have key2 : ∀ x y : R, x * y = 1 →
      (x + y) ^ 2 = OMA.S_arxiv_2509_01602.symTwo x y + 1 := by
    intro x y h
    unfold OMA.S_arxiv_2509_01602.symTwo
    linear_combination h
  have key4 : ∀ x y : R, x * y = 1 → OMA.S_arxiv_2509_01602.symFour x y =
      OMA.S_arxiv_2509_01602.symTwo x y ^ 2 - OMA.S_arxiv_2509_01602.symTwo x y - 1 := by
    intro x y h
    unfold OMA.S_arxiv_2509_01602.symFour OMA.S_arxiv_2509_01602.symTwo
    linear_combination (-((x + y) ^ 2 + 1)) * h
  have h1 := key2 a b hab
  have h2 := key2 c d hcd
  have h3 := key2 e f hef
  have h4 := key4 a b hab
  have h5 := key4 c d hcd
  constructor
  · linear_combination ((a + b) ^ 2 + OMA.S_arxiv_2509_01602.symTwo a b + 1 +
      2 * ((c + d) * (e + f))) * h1 + (e + f) ^ 2 * h2 +
      (OMA.S_arxiv_2509_01602.symTwo c d + 1) * h3 - h4
  · linear_combination ((a + b) ^ 2 + (c + d) ^ 2 + OMA.S_arxiv_2509_01602.symTwo a b +
      OMA.S_arxiv_2509_01602.symTwo c d + 2) * h1 +
      ((a + b) ^ 2 + (c + d) ^ 2 + OMA.S_arxiv_2509_01602.symTwo a b +
      OMA.S_arxiv_2509_01602.symTwo c d + 2) * h2 - h4 - h5
