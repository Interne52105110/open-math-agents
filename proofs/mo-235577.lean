import OMAStatements.S_mo_235577
import Mathlib

/-!
Over a discrete valuation ring `R` with fraction field `K`, the class of modules that are either
isomorphic to `R`, or `m`-torsion with finitely generated socle, is a weakly finite class. It
contains `R` and `K ⧸ R`. But `K` is not weakly finite: a uniformizer is `K`-regular and `K` is
divisible, so the quotient required by (2) is trivial. The exact sequence `0 → R → K → K ⧸ R → 0`
shows that weakly finite modules do not form a Serre subcategory. We take `R = ℚ⟦X⟧`.
-/

open OMA.S_mo_235577 in
theorem OMA.solution : type_of% @OMA.S_mo_235577.main := by
  have key : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      ¬ IsSerreSubcategory R (WeaklyFinite R) := by
    intro R _ _ _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hm : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
    have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := by
      rw [hm]; exact Ideal.mem_span_singleton_self ϖ
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    have hpow : ∀ b : R, b ≠ 0 → ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = Ideal.span {b} := by
      intro b hb
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
        (s := Ideal.span {b}) (by rwa [Ne, Ideal.span_singleton_eq_bot]) hϖ
      exact ⟨n, by rw [hm, Ideal.span_singleton_pow, hn]⟩
    have memT : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : M) (b : R), b ≠ 0 → b • x = 0 →
        x ∈ mTorsion R M := by
      intro M _ _ x b hb hbx
      obtain ⟨n, hn⟩ := hpow b hb
      show ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal R) ^ n, a • x = 0
      refine ⟨n, fun a ha => ?_⟩
      rw [hn] at ha
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [mul_smul, hbx, smul_zero]
    have homFin : ∀ (N : Type) [AddCommGroup N] [Module R N] (P : Submodule R N),
        IsNoetherian R P → (∀ f : IsLocalRing.ResidueField R →ₗ[R] N, f 1 ∈ P) →
        Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] N) := by
      intro N _ _ P hP hf
      let g : (IsLocalRing.ResidueField R →ₗ[R] N) →ₗ[R] P :=
        (LinearMap.applyₗ (1 : IsLocalRing.ResidueField R)).codRestrict P hf
      have hg : Function.Injective g := by
        intro f f' hff'
        have h1 : f 1 = f' 1 := congrArg Subtype.val hff'
        refine LinearMap.ext fun c => ?_
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        have hr : IsLocalRing.residue R r = r • (1 : IsLocalRing.ResidueField R) :=
          Algebra.algebraMap_eq_smul_one r
        rw [hr, map_smul, map_smul, h1]
      exact Module.Finite.of_injective g hg
    obtain ⟨S, hS, hI, hT⟩ : ∃ S : Set (RMod R), WeaklyFiniteClass R S ∧
        (∀ M : RMod R, Nonempty (M.carrier ≃ₗ[R] R) → M ∈ S) ∧
        (∀ M : RMod R, mTorsion R M.carrier = ⊤ →
          Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M.carrier) → M ∈ S) := by
      refine ⟨{M : RMod R | (mTorsion R M.carrier = ⊤ ∧
          Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M.carrier)) ∨
          Nonempty (M.carrier ≃ₗ[R] R)}, ⟨?_, ?_, ?_, ?_⟩,
        fun M h => Or.inr h, fun M h1 h2 => Or.inl ⟨h1, h2⟩⟩
      · rintro M (⟨_, hfin⟩ | ⟨⟨e⟩⟩)
        · exact hfin
        · have : Module.Finite R M.carrier := Module.Finite.equiv e.symm
          exact homFin M.carrier ⊤ inferInstance (fun _ => Submodule.mem_top)
      · rintro M (⟨hT, _⟩ | ⟨⟨e⟩⟩) hnt r hr hreg
        · exfalso
          obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
          have hxT : x ∈ mTorsion R M.carrier := by rw [hT]; exact Submodule.mem_top
          obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal R) ^ n, a • x = 0 := hxT
          have hk : ∀ j : ℕ, r ^ j • x = 0 → x = 0 := by
            intro j
            induction j with
            | zero => intro h; simpa using h
            | succ j ih =>
              intro h
              apply ih
              apply hreg
              rw [← mul_smul, ← pow_succ']
              exact h
          exact hx (hk n (hn _ (Ideal.pow_mem_pow hr n)))
        · intro rM
          have hr0 : r ≠ 0 := by
            rintro rfl
            obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
            exact hx (hreg x (zero_smul R x))
          have : Module.Finite R M.carrier := Module.Finite.equiv e.symm
          have htors : ∀ y : M.carrier ⧸ rM, r • y = 0 := by
            intro y
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            exact LinearMap.mem_range_self _ z
          have hnt' : Nontrivial (M.carrier ⧸ rM) := by
            rw [Submodule.Quotient.nontrivial_iff]
            intro htop
            have h1 : e.symm 1 ∈ rM := by rw [htop]; exact Submodule.mem_top
            obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h1
            have h2 : e (r • y) = 1 := by
              have h3 := congrArg e hy
              simpa using h3
            rw [map_smul, smul_eq_mul] at h2
            exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal r).1 hr)
              (IsUnit.of_mul_eq_one _ h2)
          have hdM : krullDimMod R M.carrier = 1 := by
            unfold krullDimMod
            rw [e.support_eq, Module.support_of_noZeroSMulDivisors,
              Order.krullDim_eq_of_orderIso (OrderIso.Set.univ)]
            exact IsDiscreteValuationRing.ringKrullDim_eq_one R
          have hsub : ∀ p ∈ Module.support R (M.carrier ⧸ rM),
              p.asIdeal = IsLocalRing.maximalIdeal R := by
            intro p hp
            have hrp : r ∈ p.asIdeal :=
              Module.annihilator_le_of_mem_support hp (Module.mem_annihilator.2 htors)
            have hne : p.asIdeal ≠ ⊥ := fun h => hr0 (by
              rw [h] at hrp
              exact (Submodule.mem_bot R).1 hrp)
            exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hne)
          have hdQ : krullDimMod R (M.carrier ⧸ rM) = 0 := by
            unfold krullDimMod
            have : Nonempty (Module.support R (M.carrier ⧸ rM)) :=
              Module.nonempty_support_of_nontrivial.to_subtype
            have : Subsingleton (Module.support R (M.carrier ⧸ rM)) :=
              ⟨fun p q => Subtype.ext (PrimeSpectrum.ext
                ((hsub p.1 p.2).trans (hsub q.1 q.2).symm))⟩
            exact Order.krullDim_eq_zero
          refine ⟨Or.inl ⟨?_, ?_⟩, hnt', ?_⟩
          · exact Submodule.eq_top_iff'.2 fun y => memT (M.carrier ⧸ rM) y r hr0 (htors y)
          · exact homFin (M.carrier ⧸ rM) ⊤ inferInstance (fun _ => Submodule.mem_top)
          · rw [hdQ, hdM, zero_add]
      · rintro M (⟨hT, _⟩ | ⟨⟨e⟩⟩)
        · refine (Set.finite_singleton (IsLocalRing.maximalIdeal R)).subset fun I hI => ?_
          obtain ⟨hIp, x, hx⟩ := hI
          have hxT : x ∈ mTorsion R M.carrier := by rw [hT]; exact Submodule.mem_top
          obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal R) ^ n, a • x = 0 := hxT
          have hϖI : ϖ ∈ I := by
            rw [hx, Ideal.mem_radical_iff]
            refine ⟨n, ?_⟩
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
            exact hn _ (Ideal.pow_mem_pow hϖm n)
          refine Set.mem_singleton_iff.2 ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
            hIp.ne_top ?_).symm
          rw [hm, Ideal.span_singleton_le_iff_mem]
          exact hϖI
        · have : Module.Finite R M.carrier := Module.Finite.equiv e.symm
          exact associatedPrimes.finite R M.carrier
      · rintro M (⟨hT, _⟩ | ⟨⟨e⟩⟩)
        · have hsub : Subsingleton (M.carrier ⧸ mTorsion R M.carrier) :=
            Submodule.Quotient.subsingleton_iff.2 hT
          have : Subsingleton (IsLocalRing.ResidueField R →ₗ[R]
              (M.carrier ⧸ mTorsion R M.carrier)) :=
            ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
          refine Or.inl ⟨?_, inferInstance⟩
          exact Submodule.eq_top_iff'.2 fun y => by
            rw [Subsingleton.elim y 0]
            exact Submodule.zero_mem _
        · have hbot : mTorsion R M.carrier = ⊥ := by
            refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
            obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal R) ^ n, a • x = 0 := hx
            have h1 := congrArg e (hn _ (Ideal.pow_mem_pow hϖm n))
            rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h1
            rcases h1 with h1 | h1
            · exact absurd h1 (pow_ne_zero n hϖ0)
            · exact (LinearEquiv.map_eq_zero_iff e).1 h1
          exact Or.inr ⟨(Submodule.quotEquivOfEqBot _ hbot).trans e⟩
    intro hSerre
    let L : Submodule R (FractionRing R) := LinearMap.range (Algebra.linearMap R (FractionRing R))
    have hinj : Function.Injective (Algebra.linearMap R (FractionRing R)) :=
      IsFractionRing.injective R (FractionRing R)
    have hϖK : algebraMap R (FractionRing R) ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hϖ0
    have h := hSerre (RMod.mk R) (RMod.mk (FractionRing R)) (RMod.mk (FractionRing R ⧸ L))
      (Algebra.linearMap R (FractionRing R)) L.mkQ hinj (Submodule.mkQ_surjective L)
      (Submodule.ker_mkQ L)
    have hR : RMod.mk R ∈ WeaklyFinite R := ⟨S, hS, hI _ ⟨LinearEquiv.refl R R⟩⟩
    have hQtors : mTorsion R (FractionRing R ⧸ L) = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) y
      have hB : algebraMap R (FractionRing R) b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      refine memT _ _ b (nonZeroDivisors.ne_zero hb) ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hab]
      refine LinearMap.mem_range.2 ⟨a, ?_⟩
      rw [Algebra.linearMap_apply, Algebra.smul_def, div_eq_mul_inv, mul_left_comm,
        mul_inv_cancel₀ hB, mul_one]
    have hQfin : Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] (FractionRing R ⧸ L)) := by
      refine homFin (FractionRing R ⧸ L)
        (R ∙ Submodule.Quotient.mk (algebraMap R (FractionRing R) ϖ)⁻¹) inferInstance
        (fun f => ?_)
      have h1 : ϖ • f 1 = 0 := by
        rw [← map_smul]
        have : ϖ • (1 : IsLocalRing.ResidueField R) = 0 := by
          rw [← Algebra.algebraMap_eq_smul_one]
          exact (IsLocalRing.residue_eq_zero_iff ϖ).2 hϖm
        rw [this, map_zero]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f 1)
      rw [← hy] at h1 ⊢
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h1
      rw [Algebra.linearMap_apply, Algebra.smul_def] at hc
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, hc, mul_right_comm,
        mul_inv_cancel₀ hϖK, one_mul]
    have hQ : RMod.mk (FractionRing R ⧸ L) ∈ WeaklyFinite R := ⟨S, hS, hT _ hQtors hQfin⟩
    obtain ⟨S', hS', hK⟩ := h.2 ⟨hR, hQ⟩
    have h2 := hS'.2.1 _ hK (inferInstance : Nontrivial (FractionRing R)) ϖ hϖm
      (fun (y : FractionRing R) (hy : ϖ • y = 0) => by
        rw [Algebra.smul_def, mul_eq_zero] at hy
        exact hy.resolve_left hϖK)
    apply Submodule.Quotient.nontrivial_iff.1 h2.2.1
    show LinearMap.range (LinearMap.lsmul R (FractionRing R) ϖ) = ⊤
    refine Submodule.eq_top_iff'.2 fun y =>
      LinearMap.mem_range.2 ⟨(algebraMap R (FractionRing R) ϖ)⁻¹ * y, ?_⟩
    rw [LinearMap.lsmul_apply, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hϖK, one_mul]
  exact ⟨PowerSeries ℚ, inferInstance, inferInstance, inferInstance, inferInstance, key _⟩
