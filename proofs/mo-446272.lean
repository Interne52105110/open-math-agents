import OMAStatements.S_mo_446272
import Mathlib

/-!
Disproof, with m = 1 (the statement keeps all m). Let u = -1 in U(1) and G = {1, u}. It acts
freely away from zero (in dimension one only the identity fixes a nonzero vector), and
det u = -1. The invariant ring is the image of the injective map X ↦ X² on polynomials in one
variable: every polynomial is A(X²) + X B(X²), and invariance under X ↦ -X kills B(X²). So the
quotient algebra is isomorphic to a polynomial ring, hence smooth, and the first alternative
of `hasCrepantResolution` holds.
-/

open OMA.S_mo_446272 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446272.main) := by
  intro hmain
  let u : Matrix.unitaryGroup (Fin 1) ℂ := ⟨-1, by
    rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]⟩
  have uu : u * u = 1 :=
    Subtype.ext (show (-1 : Matrix (Fin 1) (Fin 1) ℂ) * (-1) = 1 by rw [neg_mul_neg, one_mul])
  let G : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) :=
    { carrier := {1, u}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul u)
        · exact Or.inr (mul_one u)
        · exact Or.inl uu
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right uu) }
  have hu : u ∈ G := Or.inr rfl
  have hfin : Finite G := by
    show Finite ↥({1, u} : Set (Matrix.unitaryGroup (Fin 1) ℂ))
    infer_instance
  have hfree : ∀ g ∈ G, ∀ v : Fin 1 → ℂ, v ≠ 0 → g.val.mulVec v = v → g = 1 := by
    intro g _ v hv hgv
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have h0 := congrFun hgv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0
    have hg00 : g.val 0 0 = 1 := mul_right_cancel₀ hv0 (h0.trans (one_mul _).symm)
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show g.val 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [Matrix.one_apply_eq]
    exact hg00
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := aeval fun _ => X 0 ^ 2
  have hinj : Function.Injective φ :=
    algebraicIndependent_iff_injective_aeval.1
      (algebraicIndependent_unique_type_iff.2 ((transcendental_X ℂ (0 : Fin 1)).pow two_pos))
  have hkey : ∀ g ∈ G, ∀ A, pullbackPoly g (φ A) = φ A := by
    intro g hg A
    have hsq : g.val 0 0 ^ 2 = 1 := by
      rcases hg with rfl | rfl
      · show (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ 2 = 1
        rw [Matrix.one_apply_eq, one_pow]
      · show (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ 2 = 1
        rw [Matrix.neg_apply, Matrix.one_apply_eq, neg_one_sq]
    have key : (pullbackPoly g).comp φ = φ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply]
      simp only [φ, aeval_X, map_pow, pullbackPoly, Fin.sum_univ_one]
      rw [mul_pow, ← map_pow, hsq, map_one, one_mul]
    exact AlgHom.congr_fun key A
  have hX : φ (X 0) = X 0 ^ 2 := aeval_X _ _
  have hdec : ∀ q : MvPolynomial (Fin 1) ℂ, ∃ A B, q = φ A + X 0 * φ B := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 0, by simp [φ]⟩
    | add p q hp hq =>
      obtain ⟨A1, B1, h1⟩ := hp
      obtain ⟨A2, B2, h2⟩ := hq
      refine ⟨A1 + A2, B1 + B2, ?_⟩
      rw [h1, h2, map_add, map_add]
      ring
    | mul_X p n hp =>
      obtain ⟨A, B, h⟩ := hp
      refine ⟨X 0 * B, A, ?_⟩
      rw [h, Subsingleton.elim n 0, map_mul, hX]
      ring
  have hψX : pullbackPoly u (X 0) = -X 0 := by
    simp only [pullbackPoly, aeval_X, Fin.sum_univ_one]
    show C ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * X 0 = -X 0
    rw [Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one, neg_one_mul]
  have hrange : φ.range = quotientAlgebra G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, rfl⟩ := (AlgHom.mem_range φ).1 hp
      show ∀ g ∈ G, pullbackPoly g (φ A) = φ A
      exact fun g hg => hkey g hg A
    · intro hp
      have hp' : pullbackPoly u p = p := hp u hu
      obtain ⟨A, B, hAB⟩ := hdec p
      rw [hAB, map_add, map_mul, hkey u hu A, hkey u hu B, hψX] at hp'
      have h2 : (2 : MvPolynomial (Fin 1) ℂ) * X 0 * φ B = 0 := by
        linear_combination -hp'
      have hB : φ B = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact absurd h' two_ne_zero
          · exact absurd h' (X_ne_zero 0)
        · exact h
      rw [hAB, hB, mul_zero, add_zero]
      exact AlgHom.mem_range_self φ A
  have hsm : Algebra.Smooth ℂ (MvPolynomial (Fin 1) ℂ) := {}
  have hs : Algebra.Smooth ℂ (quotientAlgebra G) :=
    Algebra.Smooth.of_equiv ((AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange))
  have hdet := hmain 1 G hfin hfree (Or.inl hs) u hu
  rw [Matrix.det_unique] at hdet
  change (-1 : Matrix (Fin 1) (Fin 1) ℂ) default default = 1 at hdet
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at hdet
  norm_num at hdet
