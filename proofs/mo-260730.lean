import OMAStatements.S_mo_260730
import Mathlib

/-!
Counterexample over the algebraic closure of ZMod 3 with f = X0 ^ 3 + X1 ^ 2.
Its partial derivatives are 3 X0 ^ 2 = 0, 2 X1 and 0, so the one in X1 is nonzero.
Every value c is taken by f at a point (x, 0, 0) with x ^ 3 = c, where all partial
derivatives vanish; so a polynomial g as claimed would vanish everywhere, hence be zero.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  intro h
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod 3)),
      f = X 0 ^ 3 + X 1 ^ 2 := ⟨_, rfl⟩
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ZMod 3)) 3
  have h2 : (2 : AlgebraicClosure (ZMod 3)) ≠ 0 := by
    intro h2
    have := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 3)) 3 2).1 (by exact_mod_cast h2)
    norm_num at this
  have hp : ∀ i, pderiv i f =
      3 • ((X 0 : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod 3))) ^ 2 •
        pderiv i (X 0 : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod 3)))) +
      2 • ((X 1 : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod 3))) ^ 1 •
        pderiv i (X 1 : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod 3)))) := by
    intro i
    rw [hf, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow]
  have hE : ∀ a : Fin 3 → AlgebraicClosure (ZMod 3), eval a (pderiv 0 f) = 0 ∧
      eval a (pderiv 1 f) = 2 * a 1 ∧ eval a (pderiv 2 f) = 0 := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [hp, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
      simp [h3]
    · rw [hp, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      simp
    · rw [hp, pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
      simp
  have h1ne : pderiv 1 f ≠ 0 := by
    intro h0
    have := (hE (fun _ => 1)).2.1
    rw [h0, map_zero, mul_one] at this
    exact h2 this.symm
  obtain ⟨g, hg0, hg⟩ := h (AlgebraicClosure (ZMod 3)) f ⟨1, h1ne⟩
  obtain ⟨c, hc⟩ : ∃ c, g.eval c ≠ 0 := by
    by_contra hn
    apply hg0
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_zero]
    by_contra hr
    exact hn ⟨r, hr⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 3)
  have hval : eval ![x, 0, 0] f = c := by
    rw [hf]
    simp [hx]
  obtain ⟨i, hi⟩ := hg ![x, 0, 0] (by rw [hval]; exact hc)
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi3 i with rfl | rfl | rfl
  · exact hi (hE _).1
  · exact hi ((hE _).2.1.trans (by simp))
  · exact hi (hE _).2.2
