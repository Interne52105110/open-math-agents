import OMAStatements.S_mo_358777
import Mathlib

/-!
Attach a square-zero direction to the prime two of the integer line.
Inverting two removes it, but in the special fiber the jet sending
the extra coordinate to the parameter cannot lift through order three.
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial OMA.S_mo_358777 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358777.main) := by
  intro H
  let k := ZMod 2
  let J (m : ℕ) := Ideal.span {(X : k[X]) ^ (m+1)}
  let t (m : ℕ) := Ideal.Quotient.mk (J m)
  have impossible (y : jetRing k 3) (hy : y^2 = 0)
      (he : truncHom k 1 y = t 1 X) : False := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := J 3) y
    change t 1 p = t 1 X at he
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    rw [← map_pow] at hy
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    have e : X * (1 + X*a) = p := by linear_combination -ha
    have q : (1 + X*a)^2 = X^2*b := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := k)))
      rw [← mul_pow,e,hb]
      ring
    have z := congrArg (eval 0) q
    simp [k] at z
  let I : Ideal ℤ[X] := Ideal.span {X^2, 2*X}
  let R := ℤ[X] ⧸ I
  let π := Ideal.Quotient.mk I
  have sq : (π X)^2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have dbl : 2 * π X = 0 := by
    have h : π (2*X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_mul,map_ofNat] at h
    exact h
  have lift (B : Type) [CommRing B] (g : ℤ[X] →+* B)
      (a : (g X)^2 = 0) (b : 2*g X = 0) : ∃ f : R →+* B, f (π X) = g X := by
    have h : I ≤ RingHom.ker g := by
      rw [Ideal.span_le]
      simp [Set.subset_def,RingHom.mem_ker,a,map_ofNat,b]
    exact ⟨Ideal.Quotient.lift I g (fun _ hx => h hx), rfl⟩
  let S := Localization.Away (2 : ℤ)
  let u := algebraMap ℤ S
  obtain ⟨w,hw⟩ := lift S (u.comp (evalRingHom 0)) (by simp) (by simp)
  have wx : w (π X) = 0 := by simpa using hw
  have ker (r : R) (hr : w r = 0) : r^2 = 0 ∧ 2*r = 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) r
    obtain ⟨a,ha⟩ := X_dvd_iff.mpr (show (p - C (p.coeff 0)).coeff 0 = 0 by simp)
    have de : π p = (p.coeff 0 : R) + π X * π a := by
      have h : p = C (p.coeff 0) + X*a := by linear_combination ha
      conv_lhs => rw [h]
      rw [map_add,map_mul]
      simp
    change w (π p) = 0 at hr
    rw [de,map_add,map_mul,wx,zero_mul,add_zero,map_intCast] at hr
    have h0 : p.coeff 0 = 0 := by
      have hh : u (p.coeff 0) = u 0 := by simp [u,hr]
      obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (2 : ℤ) hh
      exact mul_left_cancel₀ (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hn
    change (π p)^2 = 0 ∧ 2*π p = 0
    rw [de,h0,Int.cast_zero,zero_add,mul_pow,sq,zero_mul,← mul_assoc,dbl,zero_mul]
    exact ⟨rfl,rfl⟩
  let _ : Algebra R S := w.toAlgebra
  have loc : IsLocalization.Away (2 : R) S := by
    apply IsLocalization.Away.mk
    · change IsUnit (w 2)
      rw [map_ofNat]
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := S) (2 : ℤ))
    · intro s
      obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (2 : ℤ) s
      refine ⟨n,(a : R),?_⟩
      change s * w 2 ^ n = w (a : R)
      rw [map_ofNat,map_intCast]
      simpa using ha
    · intro a b hab
      have h := (ker (a-b) (by rw [map_sub,sub_eq_zero]; exact hab)).2
      exact ⟨1,by rw [pow_one]; exact sub_eq_zero.mp (by rw [← mul_sub]; exact h)⟩
  let Y := Spec (.of ℤ)
  let V := Spec (.of R)
  let f : V ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
  have gen : GenEtale f := by
    let i := Spec.map (CommRingCat.ofHom w)
    refine ⟨Spec (.of S),i,IsOpenImmersion.of_isLocalization (S := S) (2 : R),?_,?_⟩
    · change DenseRange (PrimeSpectrum.comap w)
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
      exact fun r hr => show IsNilpotent r from ⟨2,(ker r hr).1⟩
    · rw [specZIsTerminal.hom_ext (i ≫ f) (Spec.map (CommRingCat.ofHom u))]
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom u)) :=
        IsOpenImmersion.of_isLocalization (S := S) (2 : ℤ)
      infer_instance
  have lci : LCIOver f := by
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))
    refine ⟨_,g,?_,Spec.map (CommRingCat.ofHom π),?_,specZIsTerminal.hom_ext _ _⟩
    · apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      change RingHom.Smooth (algebraMap ℤ ℤ[X])
      apply RingHom.smooth_algebraMap.mpr
      constructor <;> infer_instance
    · exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective)
  have sy : IsIso (terminal.from Y) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  obtain ⟨D⟩ := H V Y f (by unfold SchemeSeparated; infer_instance)
    (by unfold SchemeSeparated; infer_instance) gen lci (by infer_instance)
  let g := (t 1).comp (mapRingHom (Int.castRingHom k))
  have gx : g X = t 1 X := by simp [g]
  obtain ⟨a,ha⟩ := lift (jetRing k 1) g (by
    rw [gx,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))) (by
    have hz : (2 : k[X]) = 0 := by
      change (2 : (ZMod 2)[X]) = 0
      have hc := congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2 : ZMod 2) = 0 by decide)
      rw [map_ofNat,map_zero] at hc
      exact hc
    have h := congrArg (t 1) hz
    rw [map_ofNat,map_zero] at h
    rw [h,zero_mul])
  let x : jetScheme k 1 ⟶ V := Spec.map (CommRingCat.ofHom a)
  obtain ⟨x',_,_,hx,_⟩ := D.newton_lift 1 k (x ≫ f) x rfl
  let b := Spec.preimage x'
  have hb : b ≫ CommRingCat.ofHom (truncHom k 1) = CommRingCat.ofHom a := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map b = x' from Spec.map_preimage x']
    exact hx
  refine impossible (b.hom (π X)) (by rw [← map_pow,sq,map_zero]) ?_
  exact (congrArg (fun m => m.hom (π X)) hb).trans (ha.trans gx)
