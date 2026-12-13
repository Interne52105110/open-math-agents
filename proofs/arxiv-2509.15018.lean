import OMAStatements.S_arxiv_2509_15018
import Mathlib

/-!
The coefficient variable is odd. Graded commutativity would force its square to equal its negative, which fails upon evaluation at one.
-/

open OMA.S_arxiv_2509_15018 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨d, _, _, _, _, comm⟩
  have hh : homogeneous true h := by
    simp [homogeneous, sigma, signed, h]
  have e := comm true true h h hh hh
  have k := congrArg (fun p : A => Polynomial.eval (1 : ℤ) (Polynomial.eval 0 p)) e
  norm_num [signed, h] at k