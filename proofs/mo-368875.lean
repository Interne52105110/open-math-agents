import OMAStatements.S_mo_368875
import Mathlib

/-!
The cover map is an open quotient, and open rectangles give openness of both projections.
Factor each chart map through a polynomial substitution followed by an injective
change of monomial indices. Polynomial induction tracks the error of substitution.
The square-zero extension supplies two distinct lifts over the origin.
-/

open OMA.S_mo_368875 MvPolynomial Set TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_368875.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S ι _ U ho hu
    let f : (Σ i, U i) → S := fun a => a.2.1
    have hc : Continuous f := continuous_sigma_iff.mpr fun _ => continuous_subtype_val
    have hop : IsOpenMap f := isOpenMap_sigma.mpr fun i => (ho i).isOpenMap_subtype_val
    have hs : Function.Surjective f := by
      intro x
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hu x
      exact ⟨⟨i, x, hi⟩, rfl⟩
    refine ⟨fun _ => rfl, fun _ _ h => Eq.symm h, fun _ _ _ h k => Eq.trans h k,
      ?_, ?_, ?_, ?_⟩
    · intro s h
      obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp h
      apply isOpen_iff_forall_mem_open.mpr
      rintro _ ⟨⟨⟨a,b⟩, hab⟩, hp, rfl⟩
      obtain ⟨A,B,hA,hB,ha,hb,hsub⟩ := isOpen_prod_iff.mp ht a b hp
      refine ⟨A ∩ f ⁻¹' (f '' B), ?_, hA.inter ((hop B hB).preimage hc),
        ha, b, hb, Eq.symm hab⟩
      rintro x ⟨hx,y,hy,e⟩
      exact ⟨⟨(x,y), e.symm⟩, hsub ⟨hx,hy⟩, rfl⟩
    · intro s h
      obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp h
      apply isOpen_iff_forall_mem_open.mpr
      rintro _ ⟨⟨⟨a,b⟩, hab⟩, hp, rfl⟩
      obtain ⟨A,B,hA,hB,ha,hb,hsub⟩ := isOpen_prod_iff.mp ht a b hp
      refine ⟨B ∩ f ⁻¹' (f '' A), ?_, hB.inter ((hop A hA).preimage hc),
        hb, a, ha, hab⟩
      rintro y ⟨hy,x,hx,e⟩
      exact ⟨⟨(x,y), e⟩, hsub ⟨hx,hy⟩, rfl⟩
    · refine ⟨Quot.lift f (fun _ _ h => h), ?_, ?_⟩
      · intro x y
        induction x using Quot.inductionOn
        induction y using Quot.inductionOn
        exact fun e => Quot.sound e
      · intro x
        obtain ⟨a, rfl⟩ := hs x
        exact ⟨Quot.mk _ a, rfl⟩
    · change IsClosed (Prod.map f f ⁻¹' diagonal S) ↔ _
      exact ((hop.prodMap hop).isQuotientMap (hc.prodMap hc)
        (hs.prodMap hs)).isClosed_preimage
  · intro K _ _
    let d : (Fin 1 →₀ ℕ) →+ ℤ :=
      { toFun := fun a => a 0
        map_zero' := by simp
        map_add' := by simp }
    let j : MvPolynomial (Fin 1) K →+* AddMonoidAlgebra K ℤ :=
      AddMonoidAlgebra.mapDomainRingHom K d
    have ji : Function.Injective j := by
      have di : Function.Injective d := by
        intro a b h
        change (a 0 : ℤ) = b 0 at h
        apply Finsupp.ext
        intro i
        rw [Subsingleton.elim i 0]
        exact_mod_cast h
      exact AddMonoidAlgebra.mapDomain_injective di
    let r : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 1) K :=
      eval₂Hom C (fun _ => X 0)
    let s : MvPolynomial (Fin 1) K →+* MvPolynomial (Fin 2) K :=
      eval₂Hom C (fun _ => X 0)
    have fac : doubledOriginMap K = j.comp r := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [doubledOriginMap, RingHom.comp_apply, r, eval₂Hom_C]
        change AddMonoidAlgebra.single (0 : ℤ) a =
          AddMonoidAlgebra.mapDomain d (AddMonoidAlgebra.single 0 a)
        rw [AddMonoidAlgebra.mapDomain_single, map_zero]
      · intro i
        simp only [doubledOriginMap, RingHom.comp_apply, r, eval₂Hom_X']
        change _ = AddMonoidAlgebra.mapDomain d
          (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℕ)) (1 : K))
        rw [AddMonoidAlgebra.mapDomain_single]
        simp [d]
    constructor
    · intro h
      obtain ⟨P,hP⟩ := h (AddMonoidAlgebra.single (-1) 1)
      rw [fac] at hP
      have hz := congrArg (fun z : AddMonoidAlgebra K ℤ => z.coeff (-1)) hP
      change Finsupp.mapDomain d (AddMonoidAlgebra.coeff (r P)) (-1) = Finsupp.single (-1 : ℤ) (1 : K) (-1) at hz
      rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same] at hz
      · exact zero_ne_one hz
      · rintro ⟨a,ha⟩
        change (a 0 : ℤ) = -1 at ha
        omega
    · intro P
      rw [fac, RingHom.comp_apply, map_eq_zero_iff j ji]
      constructor
      · intro h
        have aux : ∀ p, ∃ q, p = s (r p) + (X 1 - X 0) * q := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => exact ⟨0, by simp [s,r]⟩
          | add a b ha hb =>
            obtain ⟨u,hu⟩ := ha
            obtain ⟨v,hv⟩ := hb
            exact ⟨u+v, by rw [map_add, map_add]; linear_combination hu + hv⟩
          | mul_X a i ha =>
            obtain ⟨u,hu⟩ := ha
            rw [map_mul, map_mul]
            fin_cases i
            · refine ⟨u * X 0, ?_⟩
              have he : s (r (X 0)) = X 0 := by simp [r,s]
              change a * X 0 = s (r a) * s (r (X 0)) + _
              rw [he]
              linear_combination X 0 * hu
            · refine ⟨u * X 1 + s (r a), ?_⟩
              have he : s (r (X 1)) = X 0 := by simp [r,s]
              change a * X 1 = s (r a) * s (r (X 1)) + _
              rw [he]
              linear_combination X 1 * hu
        simpa [h] using aux P
      · rintro ⟨q,rfl⟩
        simp [r]
  · intro K _ _
    let d : (Fin 2 →₀ ℕ) →+ ℤ × ℕ :=
      { toFun := fun a => (a 0, a 1)
        map_zero' := by simp
        map_add' := by intros; ext <;> simp }
    let j : MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
      AddMonoidAlgebra.mapDomainRingHom K d
    have ji : Function.Injective j := by
      have di : Function.Injective d := by
        intro a b h
        simp [d] at h
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      exact AddMonoidAlgebra.mapDomain_injective di
    have jc (a : K) : j (C a) = AddMonoidAlgebra.single 0 a := by
      change AddMonoidAlgebra.mapDomain d (AddMonoidAlgebra.single 0 a) = _
      rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    have jx (i : Fin 2) : j (X i) =
        AddMonoidAlgebra.single (d (Finsupp.single i 1)) 1 := by
      change AddMonoidAlgebra.mapDomain d
        (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : K)) = _
      rw [AddMonoidAlgebra.mapDomain_single]
    have fac : blowupDiagMap K = j.comp (closureQuotMap K) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [blowupDiagMap, RingHom.comp_apply, closureQuotMap, eval₂Hom_C, jc]
        rfl
      · intro i
        fin_cases i <;> simp [blowupDiagMap, closureQuotMap, jx, d,
          AddMonoidAlgebra.single_mul_single]
    have ker (p) : blowupDiagMap K p = 0 ↔ closureQuotMap K p = 0 := by
      rw [fac, RingHom.comp_apply, map_eq_zero_iff j ji]
    let s : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
      eval₂Hom C ![X 0, X 3]
    let r := closureQuotMap K
    let A : MvPolynomial (Fin 4) K := X 2 - X 0
    let B : MvPolynomial (Fin 4) K := X 1 - X 0 * X 3
    have gen (i : Fin 4) : ∃ u v, X i = s (r (X i)) + A*u + B*v := by
      fin_cases i
      · exact ⟨0,0,by simp [s,r,closureQuotMap]⟩
      · exact ⟨0,1,by simp [s,r,closureQuotMap,B]⟩
      · exact ⟨1,0,by simp [s,r,closureQuotMap,A]⟩
      · exact ⟨0,0,by simp [s,r,closureQuotMap]⟩
    refine ⟨?_, ker, ?_, ?_, ?_, ?_, ?_⟩
    · intro P
      rw [ker]
      constructor
      · intro h
        have aux : ∀ p, ∃ u v, p = s (r p) + (A*u + B*v) := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => exact ⟨0,0,by simp [s,r,closureQuotMap]⟩
          | add a b ha hb =>
            obtain ⟨u,v,hu⟩ := ha
            obtain ⟨w,z,hw⟩ := hb
            exact ⟨u+w,v+z,by rw [map_add,map_add]; linear_combination hu + hw⟩
          | mul_X a i ha =>
            obtain ⟨u,v,hu⟩ := ha
            obtain ⟨w,z,hw⟩ := gen i
            refine ⟨u * X i + s (r a) * w, v * X i + s (r a) * z, ?_⟩
            rw [map_mul,map_mul]
            linear_combination X i * hu + s (r a) * hw
        change r P = 0 at h
        simpa [h] using aux P
      · rintro ⟨u,v,rfl⟩
        simp [closureQuotMap]
    · have he : r.comp s = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [s,r,closureQuotMap]
        · intro i; fin_cases i <;> simp [s,r,closureQuotMap]
      exact fun p => ⟨s p, DFunLike.congr_fun he p⟩
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [firstChartIncl, closureQuotMap, blowupProjMap]
      · intro i; fin_cases i <;> simp [firstChartIncl, closureQuotMap, blowupProjMap]
    · let q : (TrivSqZeroExt K K) →+* K := (fstHom K K K).toRingHom
      let α : K → MvPolynomial (Fin 2) K →+* (TrivSqZeroExt K K) :=
        fun a => eval₂Hom (inlHom K K) ![0, inr a]
      refine ⟨(TrivSqZeroExt K K), inferInstance, q, fun a => ⟨inl a,rfl⟩, ?_, α 0, α 1, ?_, ?_, ?_⟩
      · intro a b ha hb
        change a.fst = 0 at ha
        change b.fst = 0 at hb
        apply TrivSqZeroExt.ext <;> simp [ha,hb]
      · apply MvPolynomial.ringHom_ext
        · intro a; simp [α,blowupProjMap]
        · intro i; fin_cases i <;> simp [α,blowupProjMap]
      · apply MvPolynomial.ringHom_ext
        · intro a; simp [α]
        · intro i; fin_cases i <;> simp [α,q]
      · intro h
        have e := DFunLike.congr_fun h (X 1)
        simpa [α] using congrArg TrivSqZeroExt.snd e
    · refine ⟨fun a => eval ![0,a], ?_, ?_⟩
      · intro a b h
        simpa using DFunLike.congr_fun h (X 1)
      · intro a
        simp [blowupProjMap]
    · rintro ⟨φ,h,k⟩
      simp [blowupProjMap] at h k
      simp [h] at k
