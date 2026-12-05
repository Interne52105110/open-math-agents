import OMAStatements.S_mo_352727
import Mathlib

/-!
In a graph chart, the orthogonal complement of the graph of `A` is the graph of `-Aᴴ` in the
opposite chart (the inner product vanishes and both have the complementary dimension).
Zero loci of polynomials at `-Aᴴ` are zero loci at `A` of the conjugated and substituted
polynomials, so chart-closedness transfers along `perp`, which is a bijection.
-/

open OMA.S_mo_352727 Matrix in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k l h U hU
  have key : ∀ {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (A : Matrix (Fin l) (Fin k) ℂ),
      (graphChart e A).1ᗮ = (graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ)).1 := by
    intro n k l e A
    have hkl : k + l = n := by simpa using Fintype.card_congr e
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      rw [show (graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ)).1
        = (graphMap ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ)).range from rfl] at hv
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [show (graphChart e A).1 = (graphMap e A).range from rfl] at hu
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hsplit : WithLp.ofLp (graphMap ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) y)
          ⬝ᵥ star (WithLp.ofLp (graphMap e A x)) = (-Aᴴ *ᵥ y) ⬝ᵥ star x + y ⬝ᵥ star (A *ᵥ x) := by
        simp only [dotProduct]
        rw [← e.sum_comp, Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [graphMap]
      rw [hsplit, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm y, Matrix.star_mulVec,
        ← dotProduct_mulVec, dotProduct_comm (star x), neg_add_cancel]
    · rw [(graphChart _ _).2]
      exact (Submodule.finrank_add_finrank_orthogonal' (by rw [(graphChart e A).2,
        finrank_euclideanSpace_fin, hkl])).symm
  have hpoly : ∀ {a b : ℕ} (p : MvPolynomial (Fin a × Fin b) ℂ) (A : Matrix (Fin b) (Fin a) ℂ),
      MvPolynomial.eval (fun ij => A ij.1 ij.2) (MvPolynomial.bind₁
        (fun ij : Fin a × Fin b => -MvPolynomial.X (ij.2, ij.1)) (MvPolynomial.map (starRingEnd ℂ) p))
        = starRingEnd ℂ (MvPolynomial.eval (fun ij => (-Aᴴ) ij.1 ij.2) p) := by
    intro a b p A
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p ij hp => simp [hp]
  have transfer : ∀ {a b : ℕ} (Z : Set (Grass n a)) (Z' : Set (Grass n b)),
      (∀ (e : Fin a ⊕ Fin b ≃ Fin n) (A : Matrix (Fin b) (Fin a) ℂ),
        graphChart e A ∈ Z ↔ graphChart ((Equiv.sumComm (Fin b) (Fin a)).trans e) (-Aᴴ) ∈ Z') →
      chartClosed (l := a) Z' → chartClosed (l := b) Z := by
    intro a b Z Z' hZ hZ' e
    obtain ⟨E, hE⟩ := hZ' ((Equiv.sumComm (Fin b) (Fin a)).trans e)
    refine ⟨(fun p => MvPolynomial.bind₁ (fun ij : Fin a × Fin b => -MvPolynomial.X (ij.2, ij.1))
      (MvPolynomial.map (starRingEnd ℂ) p)) '' E, fun A => ?_⟩
    rw [hZ, hE]
    simp only [Set.forall_mem_image, hpoly, map_eq_zero]
  have hinj : Function.Injective (perp h) := by
    intro V W hVW
    apply Subtype.ext
    have := congrArg (fun X : Grass n l => X.1ᗮ) hVW
    dsimp only [perp] at this
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at this
  have hsurj : Function.Surjective (perp h) := by
    intro W
    refine ⟨⟨W.1ᗮ, Submodule.finrank_add_finrank_orthogonal' (by
      rw [W.2, finrank_euclideanSpace_fin]; omega)⟩, Subtype.ext ?_⟩
    exact Submodule.orthogonal_orthogonal W.1
  have hperp : ∀ (e : Fin k ⊕ Fin l ≃ Fin n) (A : Matrix (Fin l) (Fin k) ℂ),
      perp h (graphChart e A) = graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) :=
    fun e A => Subtype.ext (key e A)
  refine ⟨transfer _ _ ?_ hU.1, ?_⟩
  · intro e' B
    have heq : (Equiv.sumComm (Fin l) (Fin k)).trans ((Equiv.sumComm (Fin k) (Fin l)).trans e')
        = e' := by
      ext x
      cases x <;> rfl
    have hV : perp h (graphChart ((Equiv.sumComm (Fin k) (Fin l)).trans e') (-Bᴴ))
        = graphChart e' B := by
      rw [hperp, heq, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    rw [Set.mem_compl_iff, Set.mem_compl_iff, ← hV, hinj.mem_set_image]
  · intro Z' hZ' hsub
    have hpre : perp h ⁻¹' Z' = Set.univ :=
      hU.2 _ (transfer _ _ (fun e A => by rw [Set.mem_preimage, hperp e A]) hZ')
        (fun V hV => hsub ⟨V, hV, rfl⟩)
    apply Set.eq_univ_of_forall
    intro W
    obtain ⟨V, rfl⟩ := hsurj W
    exact (Set.eq_univ_iff_forall.mp hpre V : _)
