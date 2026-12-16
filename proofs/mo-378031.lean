import OMAStatements.S_mo_378031
import Mathlib

/-!
Divisibility of powers detects the missing linear coordinate.
Extract the quadratic part by two applications of polynomial induction.
Undo the chart substitution in the fraction field, and clear denominators
on the two generators to prove surjectivity after localization.
-/

open OMA.S_mo_378031 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_378031.main := by
  intro k _
  let P := MvPolynomial (Fin 2) k
  let R := pinchedSubring k
  let x : P := X 0
  let y : P := X 1
  have hc (a : k) : (C a : P) ∈ R := by
    change coeff expX (C a) = 0 ∧ coeff expY (C a) = 0
    have hn (i : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have := DFunLike.congr_fun h i
      simp at this
    simp [coeff_C, expX, expY, hn]
  have quad (i j : Fin 2) (p : P) : X i * X j * p ∈ R := by
    change coeff expX _ = 0 ∧ coeff expY _ = 0
    fin_cases i <;> fin_cases j <;>
      simp [mul_assoc, coeff_X_mul', expX, expY]
  have splitP (p : P) : ∃ a b : P, p = C (constantCoeff p) + x*a + y*b := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨a,b,h⟩ := hp
      obtain ⟨c,d,g⟩ := hq
      refine ⟨a+c,b+d, ?_⟩
      rw [map_add, map_add]
      linear_combination h + g
    | mul_X p i _ =>
      fin_cases i
      · exact ⟨p,0,by simp [x, mul_comm]⟩
      · exact ⟨0,p,by simp [y, mul_comm]⟩
  have chart (i j : Fin 2) (hij : i ≠ j) (s : R) (hs : s.val = X i ^ 2)
      (F : P →+* P) (hC : ∀ a : k, F (C a) = C a)
      (hi : F (X i) = X i) (hj : F (X j) = X i * X j) :
      ∃ e : Localization.Away s ≃+* Localization.Away (X i : P),
        ∀ r : R, e (algebraMap R (Localization.Away s) r) =
          algebraMap P (Localization.Away (X i : P)) (F r) := by
    have casesij (l : Fin 2) : l = i ∨ l = j := by omega
    let f := F.comp R.subtype
    have hf (a : R) : f a = F a.val := rfl
    have hfs : f s = X i ^ 2 := by rw [hf, hs, map_pow, hi]
    let A := Localization.Away s
    let B := Localization.Away (X i : P)
    have : IsLocalization.Away (f s) B := by
      rw [hfs, sq]
      exact IsLocalization.Away.mul_of_isUnit _ _ (IsLocalization.Away.algebraMap_isUnit _)
    let L := IsLocalization.Away.map A B f s
    refine ⟨RingEquiv.ofBijective L ⟨?_, ?_⟩, fun r => ?_⟩
    · apply (IsLocalization.Away.map_injective_iff B f s).mpr
      intro a ha
      let g := algebraMap P (FractionRing P)
      have hg : Function.Injective g := IsFractionRing.injective P _
      have hn : g (X i) ≠ 0 := (map_ne_zero_iff g hg).mpr (X_ne_zero i)
      let H := eval₂Hom (g.comp C) (fun l => if l = i then g (X i) else g (X j) / g (X i))
      have he : H.comp F = g := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [H, hC]
        · intro l
          rcases casesij l with rfl | rfl
          · simp [H, hi]
          · rw [RingHom.comp_apply, hj, map_mul]
            simp [H, Ne.symm hij]
            rw [mul_comm, div_mul_cancel₀ _ hn]
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      apply Subtype.ext
      change a.val = 0
      apply hg
      rw [← he, RingHom.comp_apply, ← hf, ha, map_zero, map_zero]
    · apply (IsLocalization.Away.map_surjective_iff A B f s).mpr
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => exact ⟨⟨C c,hc c⟩,0,by rw [hf, pow_zero, one_mul]; exact hC c⟩
      | add p q hp hq =>
        obtain ⟨a,m,ha⟩ := hp
        obtain ⟨b,n,hb⟩ := hq
        exact ⟨s^n*a+s^m*b,m+n,by rw [map_add,map_mul,map_mul,map_pow,map_pow,ha,hb,pow_add]; ring⟩
      | mul_X p l hp =>
        obtain ⟨a,m,ha⟩ := hp
        have hx : ∃ b : R, f b = f s * X l := by
          rcases casesij l with rfl | rfl
          · refine ⟨⟨_,quad l l (X l)⟩, ?_⟩
            rw [hf,hfs]
            change F (X l * X l * X l) = _
            rw [map_mul,map_mul,hi,sq]
          · refine ⟨⟨_,quad i l 1⟩, ?_⟩
            rw [hf,hfs]
            change F (X i * X l * 1) = _
            rw [mul_one,map_mul,hi,hj,sq,mul_assoc]
        obtain ⟨b,hb⟩ := hx
        exact ⟨a*b,m+1,by rw [map_mul,ha,hb,pow_succ]; ring⟩
    · change L (algebraMap R A r) = _
      simp only [L, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
  refine ⟨inferInstance, inferInstance, ?_, ?_, (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime,
    (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime, ?_, ?_, ?_⟩
  · intro hn
    let a := xSq k
    let b : R := ⟨_, quad 0 0 x⟩
    have hd : a^2 ∣ b^2 := by
      refine ⟨a, Subtype.ext ?_⟩
      change (x*x*x)^2 = (x^2)^2*x^2
      ring
    obtain ⟨c,h⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ (0 : ℕ))).mp hd
    have he := congrArg Subtype.val h
    change x*x*x = x^2*c.val at he
    rw [← sq] at he
    have hh := mul_left_cancel₀ (pow_ne_zero 2 (show x ≠ 0 from X_ne_zero _)) he
    have h0 : coeff expX c.val = 0 := c.property.1
    rw [← hh] at h0
    simp [x, expX, X, coeff_monomial] at h0
  · apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨⟨_, hc c⟩, constantCoeff_C (Fin 2) c⟩
  · intro r hr
    obtain ⟨a,b,h⟩ := splitP r.val
    change constantCoeff r.val = 0 at hr
    rw [hr,map_zero,zero_add] at h
    refine ⟨?_,?_,?_⟩
    · rw [Ideal.mem_span_singleton]
      change x ∣ aeval (![x,x*y] : Fin 2 → P) r.val
      rw [h,map_add,map_mul,map_mul]
      simp only [x,y,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · rw [Ideal.mem_span_singleton]
      change y ∣ aeval (![x*y,y] : Fin 2 → P) r.val
      rw [h,map_add,map_mul,map_mul]
      simp only [x,y,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)
    · have ha : coeff expX r.val = 0 := r.property.1
      have hb : coeff expY r.val = 0 := r.property.2
      rw [h, coeff_add] at ha hb
      simp [x,y,expX,expY,coeff_X_mul',P] at ha hb
      obtain ⟨u,v,hu⟩ := splitP a
      obtain ⟨w,z,hw⟩ := splitP b
      rw [constantCoeff_eq,ha,map_zero,zero_add] at hu
      rw [constantCoeff_eq,hb,map_zero,zero_add] at hw
      let d := v+w
      let A : R := ⟨_, R.add_mem (R.add_mem (quad 0 0 (u^2)) (quad 0 1 (2*u*d)))
        (quad 1 1 (d^2+2*u*z))⟩
      let B : R := ⟨_, R.add_mem (quad 0 1 (2*d*z)) (quad 1 1 (z^2))⟩
      have he : r^2 = A*xSq k + B*ySq k := by
        apply Subtype.ext
        change r.val^2 = (x*x*u^2+x*y*(2*u*d)+y*y*(d^2+2*u*z))*x^2 +
          (x*y*(2*d*z)+y*y*z^2)*y^2
        rw [h,hu,hw]
        dsimp only [d]
        ring
      rw [he]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · exact chart 0 1 (by decide) (xSq k) rfl
      (aeval (![x,x*y] : Fin 2 → P)).toRingHom (fun c => aeval_C _ c)
      (aeval_X _ 0) (aeval_X _ 1)
  · exact chart 1 0 (by decide) (ySq k) rfl
      (aeval (![x*y,y] : Fin 2 → P)).toRingHom (fun c => aeval_C _ c)
      (aeval_X _ 1) ((aeval_X (![x*y,y] : Fin 2 → P) 0).trans (mul_comm x y))
