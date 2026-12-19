import OMAStatements.S_mo_138146
import Mathlib

/-!
Both composites send X to the class of 0 and of 2 in ℤ/(2), which agree. For a cofork s, the
condition evaluated at X gives s.π(2) = 0, so s.π kills the ideal (2) and factors through the
quotient by `Ideal.Quotient.liftₐ`; uniqueness holds since the quotient map is surjective.
For the derived cofork, a colimit would make the identity of the target equal to zero (both
maps agree after the zero map out of the zero object), so the target would be a zero object.
Its homology in degree -1 is the conormal module (2)/(4), which is nonzero since 2 ∉ (4).
-/

open CategoryTheory Limits OMA.S_mo_138146 in
theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  have h : evalZero ≫ quotientMap = evalTwo ≫ quotientMap := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    show Ideal.Quotient.mkₐ ℤ relationIdeal (Polynomial.aeval (0:ℤ) Polynomial.X) =
      Ideal.Quotient.mkₐ ℤ relationIdeal (Polynomial.aeval (2:ℤ) Polynomial.X)
    rw [Polynomial.aeval_X, Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨-1, by norm_num⟩
  have hI : ∀ s : Cofork evalZero evalTwo, ∀ a : ℤ, a ∈ relationIdeal → s.π.hom a = 0 := by
    intro s a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hc : s.π.hom (Polynomial.aeval (0:ℤ) Polynomial.X) =
        s.π.hom (Polynomial.aeval (2:ℤ) Polynomial.X) :=
      congrArg (fun φ => φ.hom Polynomial.X) s.condition
    rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero] at hc
    rw [map_mul, ← hc, zero_mul]
  refine ⟨h, ⟨Cofork.IsColimit.mk _
    (fun s => CommAlgCat.ofHom (Ideal.Quotient.liftₐ relationIdeal s.π.hom (hI s))) ?_ ?_⟩, ?_⟩
  · intro s
    apply CommAlgCat.hom_ext
    exact Ideal.Quotient.liftₐ_comp _ _ _
  · intro s m hm
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext ℤ
    have e1 : m.hom.comp (Ideal.Quotient.mkₐ ℤ relationIdeal) = s.π.hom :=
      congrArg CommAlgCat.Hom.hom hm
    exact e1.trans (Ideal.Quotient.liftₐ_comp _ _ _).symm
  · rintro ⟨hc⟩
    let _ : HasDerivedCategory (ModuleCat.{0} QuotientRing) := HasDerivedCategory.standard _
    have hid : 𝟙 quotientComplex = 0 := Cofork.IsColimit.hom_ext hc (by simp)
    have hzero : IsZero quotientComplex := (IsZero.iff_id_eq_zero _).mpr hid
    have hM := (DerivedCategory.homologyFunctor (ModuleCat.{0} QuotientRing) (-1)).map_isZero hzero
    have hM' : IsZero (ModuleCat.of QuotientRing relationIdeal.Cotangent) :=
      hM.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModuleCat.{0} QuotientRing) (-1)).app _).symm
    rw [ModuleCat.isZero_iff_subsingleton] at hM'
    have two_mem : (2:ℤ) ∈ relationIdeal := Ideal.subset_span (Set.mem_singleton 2)
    have hne : relationIdeal.toCotangent ⟨2, two_mem⟩ ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      unfold relationIdeal at h0
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h0
      norm_num at h0
    exact hne (@Subsingleton.elim _ hM' _ _)
