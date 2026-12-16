import OMAStatements.S_mo_55995
import Mathlib

/-!
Substitute the two columns to get the action. Average over the group
and use the projection on monomials to discard nontrivial weights.
Diagonal and antidiagonal matrices give the two finite families.
-/

set_option maxHeartbeats 1800000 in
open MvPolynomial Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_55995.main := by
  classical
  let A (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) := aeval fun j => ∑ i, g.val i j • X i
  have act (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j : Fin 2) : A g (X j) = ∑ i, g.val i j • X i := aeval_X _ _
  have oneA (p : (MvPolynomial (Fin 2) ℂ)) : A 1 p = p := by
    have e : A 1 = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [act]
      simp [one_apply]
    exact DFunLike.congr_fun e p
  have mulA (g h : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (p : (MvPolynomial (Fin 2) ℂ)) : A (g*h) p = A g (A h p) := by
    have e : A (g*h) = (A g).comp (A h) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, act, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul, map_add, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      ring
    exact DFunLike.congr_fun e p
  let ρ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ →* ((MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ)) :=
    { toFun := fun g => AlgEquiv.ofAlgHom (A g) (A g⁻¹)
        (by ext1 p; simp [← mulA, oneA]) (by ext1 p; simp [← mulA, oneA])
      map_one' := by ext1 p; exact oneA p
      map_mul' := by intro g h; ext1 p; exact mulA g h p }
  have ax (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j : Fin 2) : ρ g (X j) = ∑ i, g.val i j • X i := act g j
  let S (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) :=
    { carrier := {p | ∀ g ∈ G, ρ g p = p}
      algebraMap_mem' := fun c g _ => (ρ g).commutes c
      mul_mem' := fun hp hq g hg => by rw [map_mul, hp g hg, hq g hg]
      add_mem' := fun hp hq g hg => by rw [map_add, hp g hg, hq g hg] }
  have avg (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G] :
      ∃ R : (MvPolynomial (Fin 2) ℂ) →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ),
        (∀ f, R f = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g.val f) ∧
        (∀ f g, g ∈ G → ρ g (R f) = R f) ∧
        (∀ f, (∀ g ∈ G, ρ g f = f) → R f = f) ∧
        (∀ f h, h ∈ G → R (ρ h f) = R f) ∧
        (∀ p q, (∀ g ∈ G, ρ g p = p) → R (p*q) = p * R q) := by
    let R : (MvPolynomial (Fin 2) ℂ) →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ) := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (ρ g.val).toLinearMap
    have e (f : (MvPolynomial (Fin 2) ℂ)) : R f = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g.val f := by
      simp [R, LinearMap.sum_apply]
    refine ⟨R, e, ?_, ?_, ?_, ?_⟩
    · intro f g hg
      rw [e, map_smul, map_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g,hg⟩ : G)) _ _ fun h => (mulA g h.val f).symm
    · intro f hf
      rw [e]
      simp only [fun g : G => hf g.val g.property, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by positivity : (Fintype.card G : ℂ) ≠ 0),
        one_smul]
    · intro f h hh
      rw [e, e]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulRight (⟨h,hh⟩ : G)) _ _ fun g => (mulA g.val h f).symm
    · intro p q hp
      rw [e, e, mul_smul_comm, Finset.mul_sum]
      simp only [map_mul, fun g : G => hp g.val g.property]
  refine ⟨ρ, ax, fun G _ => ⟨⟨S G, rfl⟩, avg G⟩, ?_⟩

  let T (b : Bool) (z : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) :=
    if b then !![0,z; -z⁻¹,0] else !![z,0; 0,z⁻¹]
  have detT (b : Bool) {z : ℂ} (hz : z ≠ 0) : (T b z).det = 1 := by
    cases b <;> simp [T, det_fin_two, hz]
  have family (n : ℕ) (hn : n ≠ 0) (flip : Bool) (hf : flip = true → (-1 : ℂ)^n = 1) :
      ∃ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (_ : Fintype G),
        Fintype.card G = n * (if flip then 2 else 1) ∧
        (∀ g ∈ G, g.val.det = 1) ∧
        (∀ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, g ∈ G ↔ ∃ (b : Bool) (z : ℂ), (b = true → flip = true) ∧
          z^n = 1 ∧ g.val = T b z) := by
    clear avg S ax ρ mulA oneA act A
    have nz {z : ℂ} (hz : z^n = 1) : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hn] at hz
    let G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      { carrier := {g | ∃ (b : Bool) (z : ℂ), (b = true → flip = true) ∧ z^n = 1 ∧ g.val = T b z}
        one_mem' := by
          refine ⟨false, 1, by simp, one_pow _, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp [T, one_apply]
        mul_mem' := by
          rintro g h ⟨b,z,hb,hz,eg⟩ ⟨c,w,hc,hw,eh⟩
          simp only [Set.mem_ofPred_eq]
          rw [Units.val_mul, eg, eh]
          cases b <;> cases c
          · refine ⟨false,z*w,by simp, by rw [mul_pow,hz,hw,one_mul], ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, mul_comm]
          · refine ⟨true,z*w,hc, by rw [mul_pow,hz,hw,one_mul], ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, mul_comm]
          · refine ⟨true,z*w⁻¹,hb, by rw [mul_pow,inv_pow,hz,hw,inv_one,one_mul], ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, mul_comm]
          · refine ⟨false,-1*(z*w⁻¹),by simp, by rw [mul_pow,hf (hb rfl),mul_pow,inv_pow,hz,hw,inv_one,one_mul,one_mul], ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, mul_comm]
        inv_mem' := by
          rintro g ⟨b,z,hb,hz,eg⟩
          have aux (B : (Matrix (Fin 2) (Fin 2) ℂ)) (h : T b z * B = 1) : (g⁻¹).val = B := by
            rw [← eg] at h
            exact left_inv_eq_right_inv g.inv_val h
          cases b
          · refine ⟨false,z⁻¹,hb,by rw [inv_pow,hz,inv_one],aux _ ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, nz hz, one_apply]
          · refine ⟨true,-1*z,hb,by rw [mul_pow,hf (hb rfl),hz,one_mul],aux _ ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two, nz hz, one_apply] }
    let B := {b : Bool // b = true → flip = true}
    let F : rootsOfUnity n ℂ × B → G := fun p =>
      let z : ℂ := p.1.val.val
      let g := GeneralLinearGroup.mkOfDetNeZero (T p.2.val z)
        ((detT _ p.1.val.ne_zero).trans_ne one_ne_zero)
      ⟨g,p.2.val,z,p.2.property,(mem_rootsOfUnity' ..).mp p.1.property,rfl⟩
    have bij : Function.Bijective F := by
      constructor
      · rintro ⟨z,⟨b,hb⟩⟩ ⟨w,⟨c,hc⟩⟩ h
        have e : T b z.val.val = T c w.val.val := congrArg (fun x : G => x.val.val) h
        have h0 := congrFun (congrFun e 0) 0
        have h1 := congrFun (congrFun e 0) 1
        cases b <;> cases c
        · exact Prod.ext (Subtype.ext (Units.ext h0)) rfl
        · exact False.elim (z.val.ne_zero h0)
        · exact False.elim (w.val.ne_zero h0.symm)
        · exact Prod.ext (Subtype.ext (Units.ext h1)) rfl
      · rintro ⟨g, b,z,hb,hz,eg⟩
        let u := Units.mk0 z (nz hz)
        exact ⟨(⟨u,(mem_rootsOfUnity' ..).mpr hz⟩,⟨b,hb⟩),Subtype.ext (Units.ext eg.symm)⟩
    let _ : NeZero n := ⟨hn⟩
    have cb : Nat.card B = if flip then 2 else 1 := by
      unfold B
      cases flip <;> rw [Nat.card_eq_fintype_card] <;> decide
    let _ : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite _
    let _ : Fintype G := Fintype.ofEquiv _ (Equiv.ofBijective F bij)
    refine ⟨G, inferInstance, ?_, ?_, fun _ => Iff.rfl⟩
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective F bij),
        Nat.card_prod, Complex.card_rootsOfUnity, cb]
    · rintro g ⟨b,z,_,hz,eg⟩
      rw [eg, detT b (nz hz)]
  let x : MvPolynomial (Fin 2) ℂ := X 0
  let y : MvPolynomial (Fin 2) ℂ := X 1
  have diag (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (z : ℂ) (e : g.val = T false z) :
      ρ g x = z • x ∧ ρ g y = z⁻¹ • y := by
    simp [x,y,ax,e,T,Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨G, inst, card, det, mem⟩ := family n (by omega) false (by simp)
    let L := Algebra.adjoin ℂ ({x^n,y^n,x*y} : Set (MvPolynomial (Fin 2) ℂ))
    refine ⟨G, inst, by simpa using card, det, ?_, (mul_pow x y n).symm⟩
    intro f
    have sub : L ≤ S G := by
      apply Algebra.adjoin_le
      intro p hp a ha
      obtain ⟨b,w,hb,hw,ea⟩ := (mem a).mp ha
      cases b
      · obtain ⟨h1,h2⟩ := diag a w ea
        have nw : w ≠ 0 := by rintro rfl; simp [zero_pow (by omega : n ≠ 0)] at hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl|rfl|rfl
        · rw [map_pow,h1,smul_pow,hw,one_smul]
        · rw [map_pow,h2,smul_pow,inv_pow,hw,inv_one,one_smul]
        · rw [map_mul,h1,h2,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ nw,one_smul]
      · cases hb rfl
    change f ∈ S G ↔ f ∈ L
    constructor
    · intro h
      obtain ⟨R,_,_,fix,inv,_⟩ := avg G
      let z := Complex.exp (2 * Real.pi * Complex.I / n)
      have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
      have nz : z ≠ 0 := prim.ne_zero (by omega)
      let g := GeneralLinearGroup.mkOfDetNeZero (T false z)
        (by rw [detT _ nz]; exact one_ne_zero)
      have hg := (mem g).mpr ⟨false,z,by simp,prim.pow_eq_one,rfl⟩
      obtain ⟨hx,hy⟩ := diag g z rfl
      have gen (u v : MvPolynomial (Fin 2) ℂ) (hu : u^n ∈ L) (huv : u*v ∈ L)
          (i j : ℕ) (hle : j ≤ i) (he : z^i = z^j) : u^i*v^j ∈ L := by
        have hd := (prim.pow_eq_one_iff_dvd (i-j)).mp (by
          rw [pow_sub₀ _ nz hle, he, mul_inv_cancel₀ (pow_ne_zero _ nz)])
        obtain ⟨k,hk⟩ := hd
        rw [show i = n*k+j by omega, pow_add, pow_mul, mul_assoc, ← mul_pow]
        exact L.mul_mem (L.pow_mem hu _) (L.pow_mem huv _)
      have hn1 : x^n ∈ L := Algebra.subset_adjoin (by simp)
      have hn2 : y^n ∈ L := Algebra.subset_adjoin (by simp)
      have hxy : x*y ∈ L := Algebra.subset_adjoin (by simp)
      rw [← fix f h, f.as_sum, map_sum]
      apply L.sum_mem
      intro d _
      rw [monomial_eq, d.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two,
        ← MvPolynomial.smul_eq_C_mul, map_smul]
      apply L.smul_mem
      generalize d 0 = i
      generalize d 1 = j
      change R (x^i*y^j) ∈ L
      have e := inv (x^i*y^j) g hg
      rw [map_mul, map_pow, map_pow, hx, hy, smul_pow, smul_pow, smul_mul_assoc,
        mul_smul_comm, smul_smul, inv_pow, map_smul] at e
      by_cases he : z^i = z^j
      · have hl : x^i*y^j ∈ L := by
          rcases le_total j i with hle|hle
          · exact gen x y hn1 hxy i j hle he
          rw [mul_comm]
          exact gen y x hn2 (by rwa [mul_comm]) j i hle he.symm
        rw [fix _ (sub hl)]
        exact hl
      · have h0 : (z^i*(z^j)⁻¹-1) • R (x^i*y^j) = 0 := by rw [sub_smul,e,one_smul,sub_self]
        have ne : z^i*(z^j)⁻¹ ≠ 1 := by
          rw [← div_eq_mul_inv, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ nz)]
          exact he
        rw [(smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ne)]
        exact L.zero_mem
    · exact fun h => sub h
  · clear avg S
    intro n hn
    obtain ⟨G,inst,card,det,mem⟩ := family (2*n) (by omega) true (by intro; rw [pow_mul]; norm_num)
    clear family detT
    refine ⟨G,inst,by simp at card; omega,det,?_⟩
    constructor
    · intro g hg
      obtain ⟨b,z,_,hz,eg⟩ := (mem g).mp hg
      have nz : z ≠ 0 := by rintro rfl; simp [zero_pow (by omega : 2*n ≠ 0)] at hz
      have eq : ρ g (x*y) = if b then -(x*y) else x*y := by
        rw [map_mul]
        cases b
        · obtain ⟨h1,h2⟩ := diag g z eg
          rw [h1,h2,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ nz,one_smul]
          rfl
        · have h1 : ρ g x = (-z⁻¹) • y := by simp [x,y,ax,eg,T,Fin.sum_univ_two]
          have h2 : ρ g y = z • x := by simp [x,y,ax,eg,T,Fin.sum_univ_two]
          rw [h1,h2,smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul,inv_mul_cancel₀ nz,
            neg_smul,one_smul,mul_comm]
          rfl
      change ρ g (x^2*y^2) = x^2*y^2 ∧ ρ g (x^(2*n)+y^(2*n)) = x^(2*n)+y^(2*n) ∧
        ρ g (x*y*(x^(2*n)-y^(2*n))) = x*y*(x^(2*n)-y^(2*n))
      rw [← mul_pow, map_pow, eq, map_add, map_mul, map_sub, eq, map_pow, map_pow]
      cases b
      · obtain ⟨h1,h2⟩ := diag g z eg
        rw [h1,h2,smul_pow,smul_pow,inv_pow,hz,inv_one,one_smul,one_smul]
        simp
      · have h1 : ρ g x = (-z⁻¹) • y := by simp [x,y,ax,eg,T,Fin.sum_univ_two]
        have h2 : ρ g y = z • x := by simp [x,y,ax,eg,T,Fin.sum_univ_two]
        rw [h1,h2,smul_pow,smul_pow,(even_two_mul n).neg_pow, inv_pow,hz,inv_one,one_smul,
          one_smul,if_pos rfl,neg_sq,eq_self_iff_true,true_and]
        constructor <;> ring
    · simp only [mul_pow, pow_mul]
      ring
  · clear diag x y family detT T avg S ax ρ mulA oneA act A
    intro G inst
    constructor
    · intro g hg
      have h : (⟨g,hg⟩ : G) ^ Fintype.card G = 1 := pow_card_eq_one
      have e : g.val ^ Fintype.card G = 1 :=
        congrArg (fun a : G => a.val.val) h
      rw [← Matrix.det_pow, e, Matrix.det_one]
    · let H := ∑ g : G, g.val.val.conjTranspose * g.val.val
      have pos : H.PosDef := by
        apply Matrix.posDef_sum Finset.univ_nonempty
        intro g _
        simpa using (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit g.val.isUnit)
      refine ⟨H,pos.isHermitian,?_,?_⟩
      · intro g hg
        unfold H
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Fintype.sum_equiv (Equiv.mulRight (⟨g,hg⟩ : G))
        intro a
        simp [Matrix.mul_assoc]
      · intro v hv
        simpa only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply] using
          (Complex.pos_iff.mp (pos.dotProduct_mulVec_pos hv)).1
