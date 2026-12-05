import OMAStatements.S_mo_283398
import Mathlib

/-!
The pivot chart factors through the cone after the substitution T to T^2:
expand 2 (pivot r G) = psi (cone G) with psi sending X i to T * C (r i).
Since expand 2 is injective, cone F = z^2 forces pivot r F = T * C (r 2 ^ 2).
Hence the exceptional chart is T and the divisor chart is C (X 0) * T^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F hF
  have K : ∀ r : Fin 3 → OMA.S_mo_283398.R,
      OMA.S_mo_283398.pivot r F = Polynomial.X * Polynomial.C (r 2 ^ 2) := by
    intro r
    have hcomp : ∀ G : OMA.S_mo_283398.Q,
        Polynomial.expand OMA.S_mo_283398.R 2 (OMA.S_mo_283398.pivot r G) =
          MvPolynomial.aeval (fun i => (Polynomial.X : Polynomial OMA.S_mo_283398.R) *
            Polynomial.C (r i)) (OMA.S_mo_283398.cone G) := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, map_mul]
        simp only [OMA.S_mo_283398.pivot, OMA.S_mo_283398.cone, MvPolynomial.aeval_X, map_mul,
          Polynomial.expand_X, Polynomial.expand_C]
        ring
    have h1 := hcomp F
    rw [hF, map_pow, MvPolynomial.aeval_X] at h1
    apply Polynomial.expand_injective (n := 2) two_pos
    rw [h1, map_mul, Polynomial.expand_X, Polynomial.expand_C, Polynomial.C_pow]
    ring
  have hE : OMA.S_mo_283398.exceptionalChart F = Polynomial.X := by
    unfold OMA.S_mo_283398.exceptionalChart
    rw [K]
    simp
  have hD : OMA.S_mo_283398.divisorChart F =
      Polynomial.C (MvPolynomial.X 0 : OMA.S_mo_283398.R) * Polynomial.X ^ 2 := by
    unfold OMA.S_mo_283398.divisorChart
    rw [K]
    simp
    rw [← Polynomial.C_pow, Polynomial.eval₂_C]
    simp
  have h1 : (OMA.S_mo_283398.exceptionalChart F).natTrailingDegree = 1 := by
    rw [hE, Polynomial.natTrailingDegree_X]
  have h2 : (OMA.S_mo_283398.divisorChart F).natTrailingDegree = 2 := by
    rw [hD, Polynomial.natTrailingDegree_mul_X_pow
      (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)) 2, Polynomial.natTrailingDegree_C]
  refine ⟨h2, h1, ?_⟩
  rw [h1, h2]
  norm_num
