import OMAStatements.S_mo_441340
import Mathlib

/-!
The quotient `O/(p)` is identified with `A` through `AdjoinRoot.quotEquivQuotMap` and
`ℤ/(p) ≃ ZMod p`. Over the field `ZMod p` the quadratic either has no root (then it is
irreducible and `A` is a field), or factors as `(X - a)(X - (t - a))`: with distinct roots the
Chinese remainder theorem gives `A ≃ F × F`, with a double root the class of `X - a` is a
nonzero nilpotent. The root conditions are then matched with `p ∣ D` and with the Legendre
symbol through the identity `D = (2a - t)^2` for a root `a`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_441340.main := by
  have key2 : ∀ x y : ZMod 2, x ^ 2 - 4 * y = 0 →
      ∃ a : ZMod 2, a ^ 2 - x * a + y = 0 ∧ a = x - a := by decide
  intro p _ t u _
  dsimp only
  have hq : OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)
      = X ^ 2 - C (t : ZMod p) * X + C (u : ZMod p) := rfl
  -- part 1: the quotient of the order
  have part1 : Nonempty ((AdjoinRoot (OMA.S_mo_441340.quadratic t u) ⧸
      Ideal.span ({(p : AdjoinRoot (OMA.S_mo_441340.quadratic t u))} :
        Set (AdjoinRoot (OMA.S_mo_441340.quadratic t u)))) ≃+*
      AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) := by
    have hI : Ideal.span ({(p : AdjoinRoot (OMA.S_mo_441340.quadratic t u))} :
        Set (AdjoinRoot (OMA.S_mo_441340.quadratic t u))) =
        (Ideal.span ({(p : ℤ)} : Set ℤ)).map (AdjoinRoot.of (OMA.S_mo_441340.quadratic t u)) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hcomp : ((Int.quotientSpanNatEquivZMod p : _ ≃+* ZMod p) : _ →+* ZMod p).comp
        (Ideal.Quotient.mk (Ideal.span ({(p : ℤ)} : Set ℤ))) = Int.castRingHom (ZMod p) :=
      RingHom.ext_int _ _
    have hg : ((Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p)) :
        (ℤ ⧸ Ideal.span ({(p : ℤ)} : Set ℤ))[X] →+* (ZMod p)[X])
        ((OMA.S_mo_441340.quadratic t u).map (Ideal.Quotient.mk (Ideal.span ({(p : ℤ)} : Set ℤ))))
        = OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p) := by
      rw [RingEquiv.coe_toRingHom, Polynomial.mapEquiv_apply, Polynomial.map_map, hcomp]
      simp [OMA.S_mo_441340.quadratic]
    have hJ : Ideal.span ({OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)} :
        Set (ZMod p)[X]) =
        (Ideal.span ({(OMA.S_mo_441340.quadratic t u).map
          (Ideal.Quotient.mk (Ideal.span ({(p : ℤ)} : Set ℤ)))} : Set _)).map
          ((Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p)) :
            (ℤ ⧸ Ideal.span ({(p : ℤ)} : Set ℤ))[X] →+* (ZMod p)[X]) := by
      rw [Ideal.map_span, Set.image_singleton, hg]
    exact ⟨(Ideal.quotEquivOfEq hI).trans
      (((AdjoinRoot.quotEquivQuotMap _ _).toRingEquiv).trans (Ideal.quotientEquiv _ _ _ hJ))⟩
  -- basic facts over `ZMod p`
  have h2ne : p ≠ 2 → (2 : ZMod p) ≠ 0 := fun hp =>
    Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  have hDc : ((t ^ 2 - 4 * u : ℤ) : ZMod p) = (t : ZMod p) ^ 2 - 4 * (u : ZMod p) := by
    simp
  have hfac : ∀ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 →
      OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p) = (X - C a) * (X - C ((t : ZMod p) - a)) := by
    intro a ha
    have hu : (u : ZMod p) = a * ((t : ZMod p) - a) := by linear_combination ha
    rw [hq, hu, map_mul, map_sub]
    ring
  have hnotprod : IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) →
      ¬ Nonempty (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
        ZMod p × ZMod p) := by
    rintro hd ⟨e⟩
    have h1 : e.symm (1, 0) * e.symm (0, 1) = 0 := by
      rw [← map_mul]
      simp
    rcases mul_eq_zero.1 h1 with h | h <;> simp at h
  have hNoRoot : (¬ ∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0) →
      IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      ¬ Nonempty (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
        ZMod p × ZMod p) := by
    intro hn
    have hirr : Irreducible (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) := by
      apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · have hdeg : (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)).natDegree = 2 := by
          rw [hq]
          compute_degree!
        rw [hdeg]
        decide
      · intro x hx
        apply hn
        refine ⟨x, ?_⟩
        have hx' : (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)).eval x = 0 := hx
        rw [hq] at hx'
        simpa using hx'
    have hdom : IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) :=
      AdjoinRoot.isDomain_of_prime hirr.prime
    exact ⟨hdom, inferInstance, hnotprod hdom⟩
  have hDist : ∀ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 → a ≠ (t : ZMod p) - a →
      ¬ IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      Nonempty (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
        ZMod p × ZMod p) := by
    intro a ha hne
    have hcop : IsCoprime (Ideal.span ({X - C a} : Set (ZMod p)[X]))
        (Ideal.span ({X - C ((t : ZMod p) - a)} : Set (ZMod p)[X])) := by
      rw [Ideal.isCoprime_span_singleton_iff]
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit
    have hspan : Ideal.span ({OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)} :
        Set (ZMod p)[X]) = Ideal.span ({X - C a} : Set (ZMod p)[X]) ⊓
          Ideal.span ({X - C ((t : ZMod p) - a)} : Set (ZMod p)[X]) := by
      rw [← Ideal.mul_eq_inf_of_isCoprime hcop,Ideal.span_singleton_mul_span_singleton, hfac a ha]
    have e : AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
        ZMod p × ZMod p :=
      (Ideal.quotEquivOfEq hspan).trans ((Ideal.quotientInfEquivQuotientProd _ _ hcop).trans
        (RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv
          (Polynomial.quotientSpanXSubCAlgEquiv _).toRingEquiv))
    have hred : IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) :=
      isReduced_of_injective e e.injective
    exact ⟨fun hd => hnotprod hd ⟨e⟩, hred, ⟨e⟩⟩
  have hDouble : ∀ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 →
      a = (t : ZMod p) - a →
      ¬ IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      ¬ IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ∧
      ¬ Nonempty (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
        ZMod p × ZMod p) := by
    intro a ha heq
    have hsq : OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p) = (X - C a) ^ 2 := by
      rw [hfac a ha, ← heq, sq]
    have hε : AdjoinRoot.mk (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) (X - C a) ≠ 0 := by
      intro h
      rw [AdjoinRoot.mk_eq_zero, hsq] at h
      have h' := Polynomial.natDegree_le_of_dvd h (Polynomial.X_sub_C_ne_zero a)
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h'
      omega
    have hε2 : AdjoinRoot.mk (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) (X - C a) ^ 2
        = 0 := by
      rw [← map_pow, ← hsq]
      exact AdjoinRoot.mk_self
    refine ⟨fun hd => hε ((pow_eq_zero_iff two_ne_zero).1 hε2),
      fun hr => hε (IsNilpotent.eq_zero ⟨2, hε2⟩), ?_⟩
    rintro ⟨e⟩
    have hred : IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) :=
      isReduced_of_injective e e.injective
    exact hε (IsNilpotent.eq_zero ⟨2, hε2⟩)
  -- root-level facts
  have hL1 : (∃ x y : ZMod p, x ≠ y ∧ x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0 ∧
      y ^ 2 - (t : ZMod p) * y + (u : ZMod p) = 0) ↔
      ∃ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 ∧ a ≠ (t : ZMod p) - a := by
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      refine ⟨x, hx, fun hxx => hxy ?_⟩
      have h3 : (x - y) * (x + y - (t : ZMod p)) = 0 := by linear_combination hx - hy
      rcases mul_eq_zero.1 h3 with h | h
      · exact sub_eq_zero.1 h
      · linear_combination hxx - h
    · rintro ⟨a, ha, hne⟩
      exact ⟨a, (t : ZMod p) - a, hne, ha, by linear_combination ha⟩
  have hL4 : ∀ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 →
      (a = (t : ZMod p) - a ↔ (t : ZMod p) ^ 2 - 4 * (u : ZMod p) = 0) := by
    intro a ha
    have hsq : (t : ZMod p) ^ 2 - 4 * (u : ZMod p) = (2 * a - (t : ZMod p)) ^ 2 := by
      linear_combination (-4) * ha
    rw [hsq]
    constructor
    · intro h
      linear_combination (2 * a - (t : ZMod p)) * h
    · intro h
      have h' := (pow_eq_zero_iff two_ne_zero).1 h
      linear_combination h'
  have hL2 : (t : ZMod p) ^ 2 - 4 * (u : ZMod p) = 0 ↔
      ∃ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 ∧ a = (t : ZMod p) - a := by
    constructor
    · intro h0
      by_cases hp2 : p = 2
      · subst hp2
        exact key2 _ _ h0
      · have hw := mul_inv_cancel₀ (h2ne hp2)
        refine ⟨(t : ZMod p) * (2 : ZMod p)⁻¹, ?_, ?_⟩
        · linear_combination (-((2 : ZMod p)⁻¹) ^ 2) * h0 +
            ((t : ZMod p) ^ 2 * (2 : ZMod p)⁻¹ - (u : ZMod p) * (2 * (2 : ZMod p)⁻¹ + 1)) * hw
        · linear_combination (t : ZMod p) * hw
    · rintro ⟨a, ha, h⟩
      exact (hL4 a ha).1 h
  -- the ring-level statements
  have part2 : ¬ IsReduced (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ↔
      (p : ℤ) ∣ t ^ 2 - 4 * u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hDc, hL2]
    constructor
    · intro hnr
      by_contra hcon
      by_cases hr : ∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0
      · obtain ⟨a, ha⟩ := hr
        exact hnr (hDist a ha (fun h => hcon ⟨a, ha, h⟩)).2.1
      · exact hnr (hNoRoot hr).2.1
    · rintro ⟨a, ha, h⟩
      exact (hDouble a ha h).2.1
  have part3 : IsDomain (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) ↔
      ¬ ∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0 := by
    constructor
    · rintro hd ⟨a, ha⟩
      by_cases h : a = (t : ZMod p) - a
      · exact (hDouble a ha h).1 hd
      · exact (hDist a ha h).1 hd
    · intro hn
      exact (hNoRoot hn).1
  have part4 : Nonempty (AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)) ≃+*
      ZMod p × ZMod p) ↔
      ∃ a : ZMod p, a ^ 2 - (t : ZMod p) * a + (u : ZMod p) = 0 ∧ a ≠ (t : ZMod p) - a := by
    constructor
    · rintro ⟨e⟩
      by_cases hr : ∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0
      · obtain ⟨a, ha⟩ := hr
        by_cases h : a = (t : ZMod p) - a
        · exact absurd ⟨e⟩ (hDouble a ha h).2.2
        · exact ⟨a, ha, h⟩
      · exact absurd ⟨e⟩ (hNoRoot hr).2.2
    · rintro ⟨a, ha, h⟩
      exact (hDist a ha h).2.2
  refine ⟨part1, part2, part3, part4.trans hL1.symm, ?_⟩
  intro hp2
  have hw := mul_inv_cancel₀ (h2ne hp2)
  have hL3 : (∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0) ↔
      IsSquare ((t : ZMod p) ^ 2 - 4 * (u : ZMod p)) := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨2 * a - (t : ZMod p), by linear_combination (-4) * ha⟩
    · rintro ⟨s, hs⟩
      refine ⟨((t : ZMod p) + s) * (2 : ZMod p)⁻¹, ?_⟩
      linear_combination (-((2 : ZMod p)⁻¹) ^ 2) * hs +
        ((2 : ZMod p)⁻¹ * ((t : ZMod p) ^ 2 + (t : ZMod p) * s) -
          (u : ZMod p) * (2 * (2 : ZMod p)⁻¹ + 1)) * hw
  refine ⟨?_, ?_, ?_⟩
  · rw [part3, legendreSym.eq_neg_one_iff, hDc, hL3]
  · rw [part4]
    constructor
    · rintro ⟨a, ha, hne⟩
      have hD0 : (t : ZMod p) ^ 2 - 4 * (u : ZMod p) ≠ 0 := fun h0 => hne ((hL4 a ha).2 h0)
      rw [legendreSym.eq_one_iff p (by rw [hDc]; exact hD0), hDc]
      exact hL3.1 ⟨a, ha⟩
    · intro h1
      have hD0 : ((t ^ 2 - 4 * u : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        rw [(legendreSym.eq_zero_iff p _).2 h0] at h1
        omega
      have hsq := (legendreSym.eq_one_iff p hD0).1 h1
      rw [hDc] at hsq hD0
      obtain ⟨a, ha⟩ := hL3.2 hsq
      exact ⟨a, ha, fun h => hD0 ((hL4 a ha).1 h)⟩
  · intro f d hfd hf
    rw [hfd, legendreSym.mul, legendreSym.sq_one' p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]),
      one_mul]
