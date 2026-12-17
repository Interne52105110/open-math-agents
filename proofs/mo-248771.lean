import OMAStatements.S_mo_248771
import Mathlib

/-!
Each projection is injective by compatibility and injectivity on the
opposite chart. Project an integral fraction to each normal polynomial
ring, then cancel its common denominator on overlaps to glue the quotients.
-/

open OMA.S_mo_248771 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_248771.main := by
  have criterion {I : Type} (S : Type) [CommRing S] [IsDomain S]
      (P : I → Type) [∀ i, CommRing (P i)] [∀ i, IsDomain (P i)]
      [∀ i, IsIntegrallyClosed (P i)] (ev : ∀ i, S →+* P i)
      (inj : ∀ i, Function.Injective (ev i))
      (glue : ∀ x y : S, y ≠ 0 → ∀ q : ∀ i, P i,
        (∀ i, ev i x = q i * ev i y) → ∃ v : S, x = v*y) : IsIntegrallyClosed S := by
    apply (isIntegrallyClosed_iff (FractionRing S)).mpr
    intro z hz
    obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective S z
    have yn : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have den : algebraMap S (FractionRing S) y ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr yn
    have eq := (div_eq_iff den).mp he
    have localQ (D : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
        (g : S →+* D) (gi : Function.Injective g) : ∃ q : D, g x = q * g y := by
      let a := algebraMap D (FractionRing D)
      have ai := IsFractionRing.injective D (FractionRing D)
      have ag : Function.Injective (a.comp g) := ai.comp gi
      let l : FractionRing S →+* FractionRing D := IsFractionRing.lift ag
      have comm (w : S) : l (algebraMap S (FractionRing S) w) = a (g w) :=
        IsFractionRing.lift_algebraMap ag w
      have integ := IsIntegral.map_of_comp_eq g l (RingHom.ext fun w => (comm w).symm) hz
      obtain ⟨q,hq⟩ := (isIntegrallyClosed_iff (FractionRing D)).mp inferInstance integ
      refine ⟨q,ai ?_⟩
      rw [map_mul,hq,← comm,← comm,eq,map_mul]
    choose q hq using fun i => localQ (P i) (ev i) (inj i)
    obtain ⟨v,xv⟩ := glue x y yn q hq
    refine ⟨v, ?_⟩
    rw [← he,xv,map_mul,mul_div_cancel_right₀ _ den]
  intro I _ ni A K _ _ _ J _ B _ _ s t u _ ht
  let S := sectionRing s t u
  let P (i : I) := (integralClosure (A i) (K i))[X]
  let ev (i : I) : S →+* P i := (Pi.evalRingHom _ i).comp S.subtype
  have inj (i : I) : Function.Injective (ev i) := by
    intro x y he
    change x.val i = y.val i at he
    apply Subtype.ext
    funext j
    let e := Classical.choice (inferInstance : Nonempty (J i j))
    have eq : mapRingHom (t i j e) (x.val j) = mapRingHom (t i j e) (y.val j) := by
      rw [← x.property i j e, ← y.property i j e, he]
    exact Polynomial.map_injective (f := t i j e) (ht i j e) eq
  let i₀ := Classical.choice ni
  have dom : IsDomain S := (inj i₀).isDomain (ev i₀)
  refine ⟨dom, ?_⟩
  have normal (i : I) : IsIntegrallyClosed (integralClosure (A i) (K i)) :=
    IsIntegrallyClosed.of_isIntegrallyClosedIn _ (K i)
  have poly (D : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D] :
      IsIntegrallyClosed D[X] := by
    let L := FractionRing D
    let _ : Algebra D[X] L[X] := by apply Polynomial.algebra
    have : IsIntegrallyClosed L[X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
    suffices IsIntegrallyClosedIn D[X] L[X] from
      .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ L[X]
    refine isIntegrallyClosedIn_iff.mpr ⟨Polynomial.map_injective _ (IsFractionRing.injective _ _), ?_⟩
    refine fun {p} hp => (lifts_iff_coeff_lifts _).mpr fun n => ?_
    exact IsIntegrallyClosed.isIntegral_iff.mp (hp.coeff _)
  have pn : ∀ i, IsIntegrallyClosed (P i) := fun i =>
    @poly (integralClosure (A i) (K i)) _ _ (normal i)
  refine @criterion I S _ dom P _ _ pn ev inj ?_
  intro x y yn q hq
  have glued : q ∈ S := by
    intro i j e
    have ynj : y.val j ≠ 0 := (map_ne_zero_iff (ev j) (inj j)).mpr yn
    have nz : mapRingHom (t i j e) (y.val j) ≠ 0 :=
      (map_ne_zero_iff (mapRingHom (t i j e)) (Polynomial.map_injective (f := t i j e) (ht i j e))).mpr ynj
    apply mul_right_cancel₀ nz
    have a : x.val i = q i * y.val i := hq i
    have b : x.val j = q j * y.val j := hq j
    rw [← y.property i j e, ← map_mul, ← a, x.property i j e, b, map_mul, y.property i j e]
  exact ⟨⟨q,glued⟩,Subtype.ext (funext hq)⟩
