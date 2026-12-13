import OMAStatements.S_mo_483516
import Mathlib

/-!
Mixed partials commute by polynomial induction. The identities follow
from the product rule, and the first coordinate vector field scaled by
the first coordinate has divergence one.
-/

open OMA.S_mo_483516 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_483516.main := by
  have mixed (p : MvPolynomial (Fin 2) ℂ) :
      pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i ih =>
      fin_cases i <;> simp [pderiv_X, ih, add_comm]
  have div (p : MvPolynomial (Fin 2) ℂ) : holoDiv (hamField p) = 0 := by
    simp [holoDiv, hamField, mixed]
  refine ⟨?_, ?_, ?_, ?_, div, ?_⟩
  · intro f g
    unfold poissonBracket
    ring
  · intro f g h
    simp only [poissonBracket, pderiv_mul]
    ring
  · intro f g h
    simp only [poissonBracket, map_sub, pderiv_mul, mixed]
    ring
  · intro f g
    apply Prod.ext <;>
      simp only [lieBracket, hamField, poissonBracket, map_neg, map_sub, pderiv_mul, mixed] <;>
      ring
  · have hn : holoDiv (X 0, 0) ≠ 0 := by simp [holoDiv]
    refine ⟨_, hn, fun f he => hn ?_⟩
    rw [← he, div]
