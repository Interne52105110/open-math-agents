import OMAStatements.S_mo_219726
import Mathlib

/-!
Homomorphisms from `k[X]/(S)` to `R` correspond naturally to solutions of `S` in `R`
(send `g` to the images of the variables, and a solution `x` to the map induced by `aeval x`).
A natural bijection of solution functors then gives a natural bijection of the functors
`Hom(A, -)` and `Hom(B, -)`, and the Yoneda argument turns it into an isomorphism `A ≃ₐ B`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F
  dsimp only
  have key : ∀ (r : ℕ) (S : Finset (MvPolynomial (Fin r) k)),
      ∃ e : ∀ (R : Type _) [CommRing R] [Algebra k R],
        ((MvPolynomial (Fin r) k ⧸ Ideal.span (↑S : Set (MvPolynomial (Fin r) k))) →ₐ[k] R) ≃
          OMA.S_mo_219726.Solutions (↑S : Set (MvPolynomial (Fin r) k)) R,
        ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
          (f : R →ₐ[k] T)
          (g : (MvPolynomial (Fin r) k ⧸ Ideal.span (↑S : Set (MvPolynomial (Fin r) k))) →ₐ[k] R),
          e T (f.comp g) =
            OMA.S_mo_219726.mapSolutions (↑S : Set (MvPolynomial (Fin r) k)) f (e R g) := by
    intro r S
    refine ⟨fun R _ _ =>
      { toFun := fun g => ⟨fun i => g (Ideal.Quotient.mk
            (Ideal.span (↑S : Set (MvPolynomial (Fin r) k))) (MvPolynomial.X i)), fun p hp => by
              have h : MvPolynomial.aeval (fun i => g (Ideal.Quotient.mk
                  (Ideal.span (↑S : Set (MvPolynomial (Fin r) k))) (MvPolynomial.X i))) =
                  g.comp (Ideal.Quotient.mkₐ k
                    (Ideal.span (↑S : Set (MvPolynomial (Fin r) k)))) :=
                MvPolynomial.algHom_ext fun i => by simp
              rw [h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
                Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]⟩
        invFun := fun x => Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val) (fun a ha =>
          RingHom.mem_ker.mp ((Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr (x.property p hp)) ha))
        left_inv := fun g => by
          apply Ideal.Quotient.algHom_ext
          apply MvPolynomial.algHom_ext
          intro i
          exact MvPolynomial.aeval_X _ i
        right_inv := fun x => Subtype.ext (funext fun i => MvPolynomial.aeval_X _ i) },
      fun R T _ _ _ _ f g => Subtype.ext (funext fun i => rfl)⟩
  refine ⟨key n E, ?_⟩
  rintro ⟨ε, hε⟩
  obtain ⟨α, hα⟩ := key n E
  obtain ⟨β, hβ⟩ := key m F
  let θ : ∀ (R : Type _) [CommRing R] [Algebra k R],
      ((MvPolynomial (Fin n) k ⧸ Ideal.span (↑E : Set (MvPolynomial (Fin n) k))) →ₐ[k] R) ≃
        ((MvPolynomial (Fin m) k ⧸ Ideal.span (↑F : Set (MvPolynomial (Fin m) k))) →ₐ[k] R) :=
    fun R _ _ => (α R).trans ((ε R).trans (β R).symm)
  have hθ : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T)
      (g : (MvPolynomial (Fin n) k ⧸ Ideal.span (↑E : Set (MvPolynomial (Fin n) k))) →ₐ[k] R),
      θ T (f.comp g) = f.comp (θ R g) := by
    intro R T _ _ _ _ f g
    apply (β T).injective
    simp only [θ, Equiv.trans_apply]
    rw [hα, hε, hβ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 : ((θ _).symm (AlgHom.id k _)).comp (θ _ (AlgHom.id k _)) =
      AlgHom.id k (MvPolynomial (Fin m) k ⧸ Ideal.span (↑F : Set (MvPolynomial (Fin m) k))) := by
    rw [← hθ, AlgHom.comp_id, Equiv.apply_symm_apply]
  have h2 : (θ _ (AlgHom.id k _)).comp ((θ _).symm (AlgHom.id k _)) =
      AlgHom.id k (MvPolynomial (Fin n) k ⧸ Ideal.span (↑E : Set (MvPolynomial (Fin n) k))) := by
    apply (θ _).injective
    rw [hθ, Equiv.apply_symm_apply, AlgHom.comp_id]
  exact ⟨AlgEquiv.ofAlgHom _ _ h1 h2⟩
