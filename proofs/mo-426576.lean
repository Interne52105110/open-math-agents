import OMAStatements.S_mo_426576
import Mathlib

/-!
The statement is false as formalised. Take an algebraically closed field `k`, the rational
function field `K = k(X)` and three copies of the identity map. All degrees are one and the
images are everything. The two charts `k[X]` and `k[1/X]` form a cover with trivial first
cohomology, so the genus of `K` is `0` and every pairwise bound equals `0`: no natural number
lies strictly below it.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426576.main) := by
  intro hmain
  obtain ⟨k, _, _⟩ : ∃ (k : Type _) (_ : Field k), IsAlgClosed k :=
    ⟨AlgebraicClosure (ULift ℚ), inferInstance, inferInstance⟩
  have hm := hmain k
  have hX: Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := fun h => hX (by rw [h]; exact isAlgebraic_zero)
  have hXi : Transcendental k (RatFunc.X : RatFunc k)⁻¹ := fun h => hX (IsAlgebraic.inv_iff.mp h)
  have hK : OMA.S_mo_426576.IsCurveField k (RatFunc k) := by
    refine ⟨⟨RatFunc.X, hX, ?_⟩, ?_⟩
    · have h1 : Module.finrank (IntermediateField.adjoin k {(RatFunc.X : RatFunc k)})
          (RatFunc k) = 1 := by
        rw [RatFunc.adjoin_X]
        exact IntermediateField.finrank_top
      omega
    · intro x hx
      have hx' : IsIntegral k x := hx.isIntegral
      have hq : (minpoly k x).leadingCoeff = 1 := minpoly.monic hx'
      have h := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx')
      have h0 : Polynomial.aeval x (minpoly k x) = 0 := minpoly.aeval k x
      rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul,
        Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
        add_eq_zero_iff_eq_neg] at h0
      exact ⟨-(minpoly k x).coeff 0,
        (map_neg (algebraMap k (RatFunc k)) _).trans h0.symm⟩
  have htop : (AlgHom.id k (RatFunc k)).fieldRange = ⊤ :=
    eq_top_iff.mpr fun x _ => AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
  have hdeg : OMA.S_mo_426576.degree (AlgHom.id k (RatFunc k)) = 1 := by
    unfold OMA.S_mo_426576.degree
    rw [htop]
    exact IntermediateField.finrank_top
  have hpos : 0 < OMA.S_mo_426576.degree (AlgHom.id k (RatFunc k)) := by omega
  have hsup : (AlgHom.id k (RatFunc k)).fieldRange ⊔ (AlgHom.id k (RatFunc k)).fieldRange = ⊤ := by
    simp [htop]
  -- the two charts
  have hXT : ∀ z ∈ (Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
      (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule,
      RatFunc.X * z ∈ (Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
      (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) ?_
    · exact (Subalgebra.mem_toSubmodule _).mpr
        (mul_mem (Algebra.subset_adjoin (Set.mem_singleton _))
          ((Subalgebra.mem_toSubmodule _).mp ha))
    · have hb' := (Subalgebra.mem_toSubmodule _).mp hb
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hb'
      obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hb'
      rw [← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, mul_add, ← mul_assoc, mul_inv_cancel₀ hX0, one_mul]
      refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
      · exact (Subalgebra.mem_toSubmodule _).mpr (Polynomial.aeval_mem_adjoin_singleton k _)
      · exact (Subalgebra.mem_toSubmodule _).mpr
          (mul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (Subalgebra.algebraMap_mem _ _))
  have hP : ∀ a ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)},
      ∀ z ∈ (Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule,
      a * z ∈ (Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hXT
    | algebraMap r =>
      intro z hz
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hz
    | add x y _ _ hx hy =>
      intro z hz
      rw [add_mul]
      exact add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  have hcov : OMA.S_mo_426576.IsCover (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
      (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← Subalgebra.fg_iff_finiteType]
      exact ⟨{RatFunc.X}, by rw [Finset.coe_singleton]⟩
    · exact IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k _ hX).toRingEquiv
    · rw [eq_top_iff, ← RatFunc.adjoin_X]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Set.mem_singleton _))))
    · rw [← Subalgebra.fg_iff_finiteType]
      exact ⟨{(RatFunc.X : RatFunc k)⁻¹}, by rw [Finset.coe_singleton]⟩
    · exact IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k _ hXi).toRingEquiv
    · rw [eq_top_iff, ← RatFunc.adjoin_X]
      have hm := inv_mem (IntermediateField.subset_adjoin k
        ((Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹} : Subalgebra k (RatFunc k)) :
          Set (RatFunc k)) (Algebra.subset_adjoin (Set.mem_singleton _)))
      rw [inv_inv] at hm
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hm)
    · intro V hV
      rcases hV RatFunc.X with h | h
      · exact Or.inl (Algebra.adjoin_le (Set.singleton_subset_iff.mpr h))
      · exact Or.inr (Algebra.adjoin_le (Set.singleton_subset_iff.mpr h))
  have hcg : OMA.S_mo_426576.coverGenus (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
      (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) = 0 := by
    have hle : OMA.S_mo_426576.overlap (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) ≤
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro x ⟨a, b, rfl⟩
      exact hP a.1 a.2 b.1 (Submodule.mem_sup_right ((Subalgebra.mem_toSubmodule _).mpr b.2))
    unfold OMA.S_mo_426576.coverGenus
    have hs : Subsingleton (↥(OMA.S_mo_426576.overlap (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
        (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹})) ⧸
        ((Algebra.adjoin k {(RatFunc.X : RatFunc k)}).toSubmodule ⊔
          (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubmodule).comap
          (OMA.S_mo_426576.overlap (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
            (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹})).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr hle)
    exact Module.finrank_zero_of_subsingleton
  have hgen : OMA.S_mo_426576.genus k (RatFunc k) = 0 :=
    Nat.le_zero.mp (Nat.sInf_le ⟨_, _, hcov, hcg⟩)
  obtain ⟨B, -, h2, -, -⟩ := hm (RatFunc k) (RatFunc k) (RatFunc k) (RatFunc k)
    hK hK hK hK (AlgHom.id k (RatFunc k)) (AlgHom.id k (RatFunc k)) (AlgHom.id k (RatFunc k))
    hpos hpos hpos hsup hsup hsup
  unfold OMA.S_mo_426576.pairBound at h2
  rw [hdeg, hgen] at h2
  omega
