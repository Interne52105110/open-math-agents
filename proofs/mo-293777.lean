import OMAStatements.S_mo_293777
import Mathlib

/-!
Use finite generation over the integers and exactness. Bound effective divisors
coordinatewise, translate degree-zero classes into a fixed effective degree,
and lift a generator of the degree image.
-/

open OMA.S_mo_293777 in
theorem OMA.solution : type_of% @OMA.S_mo_293777.main := by
  classical
  have ft (A : Type) : IsFiniteType A ↔ Finite A := by
    constructor
    · rintro ⟨n,f,h⟩
      exact Finite.of_surjective f h
    · intro h
      let _ := Fintype.ofFinite A
      exact ⟨_, _, (Fintype.equivFin A).symm.surjective⟩
  have fg (A : Type) [AddCommGroup A] : IsFinitelyGenerated A ↔ Module.Finite ℤ A := by
    constructor
    · rintro ⟨n,f,h⟩
      exact Module.Finite.of_surjective f.toIntLinearMap h
    · intro h
      obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ A
      exact ⟨n,f.toAddMonoidHom,hf⟩
  have seq {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (i : A →+ B) (p : B →+ C) (h : IsShortExact i p) (hc : IsFinitelyGenerated C) :
      IsFinitelyGenerated B ↔ IsFinitelyGenerated A := by
    rw [fg, fg]
    have := (fg C).mp hc
    exact ⟨fun _ => Module.Finite.of_injective i.toIntLinearMap h.1,
      fun _ => Module.Finite.of_exact (f := i.toIntLinearMap) (g := p.toIntLinearMap)
        h.2.2 h.2.1⟩
  refine ⟨seq, ?_, ?_⟩
  · intro A B C D E _ _ _ _ i p j k h hj hd hk he
    have := (ft D).mp hd
    have fa := Finite.of_injective j hj
    have := (fg E).mp he
    exact ⟨(ft A).mpr fa, (seq i p h ((fg C).mpr
      (Module.Finite.of_injective k.toIntLinearMap hk))).mpr ((fg A).mpr inferInstance)⟩
  intro P deg H pos loc
  have eff (d : ℕ) : Finite (EffDiv deg d) := by
    obtain ⟨s,hs⟩ := loc d
    have bound (D : EffDiv deg d) (v : P) :
        D.val v ≤ (d : ℤ) ∧ (D.val v ≠ 0 → v ∈ s) := by
      have hn := D.property.1 v
      have hp := pos v
      by_cases hv : D.val v = 0
      · simp [hv]
      have h := D.property.2
      change ∑ x ∈ D.val.support, D.val x * (deg x : ℤ) = (d : ℤ) at h
      have le : D.val v * (deg v : ℤ) ≤ (d : ℤ) := by
        refine le_trans ?_ h.le
        exact Finset.single_le_sum (f := fun x => D.val x * (deg x : ℤ))
          (fun x _ => mul_nonneg (D.property.1 x) (by positivity)) (Finsupp.mem_support_iff.mpr hv)
      have hd : (1 : ℤ) ≤ deg v := by omega
      have hx : 1 ≤ D.val v := by omega
      exact ⟨by nlinarith, fun _ => hs v (by exact_mod_cast
        (show (deg v : ℤ) ≤ (d : ℤ) by nlinarith))⟩
    let enc : EffDiv deg d → (↥s → Fin (d+1)) :=
      fun D v => ⟨(D.val v).toNat, by have := (bound D v).1; omega⟩
    apply Finite.of_injective enc
    intro D E he
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ s
    · have h := congrArg Fin.val (congrFun he ⟨v,hv⟩)
      change (D.val v).toNat = (E.val v).toNat at h
      have := D.property.1 v
      have := E.property.1 v
      omega
    · exact (not_ne_iff.mp (mt (bound D v).2 hv)).trans
        (not_ne_iff.mp (mt (bound E v).2 hv)).symm
  refine ⟨fun d => (ft _).mpr (eff d), ?_⟩
  intro v g rr
  let q : (P →₀ ℤ) → PicardGroup H := Quotient.mk (linEquivSetoid H)
  let p := picDegree H
  let V : P →₀ ℤ := Finsupp.single v 1
  have dv : p (q V) = (deg v : ℤ) := by
    change divDegree deg (Finsupp.single v 1) = _
    change (Finsupp.single v (1 : ℤ)).sum (fun w n => n * (deg w : ℤ)) = _
    rw [Finsupp.sum_single_index (by simp), one_mul]
  let a := (g : ℤ) • q V
  have da : (g : ℤ) ≤ p a := by
    unfold a
    rw [map_zsmul, dv, smul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by have := pos v; omega)
  let d := (p a).toNat
  have dd : (d : ℤ) = p a := Int.toNat_of_nonneg (by omega)
  have := eff d
  have pick (x : PicardZero H) : ∃ E : EffDiv deg d, q E.val = x.val + a := by
    obtain ⟨D,hD⟩ := Quotient.exists_rep (s := linEquivSetoid H) (x.val + a)
    change q D = x.val + a at hD
    have dx : p x.val = 0 := x.property
    have eq : divDegree deg D = p a := by
      change p (q D) = _
      rw [hD, map_add, dx, zero_add]
    obtain ⟨E,he,h⟩ := rr D (da.trans_eq eq.symm)
    have de := H.deg_eq_zero h
    rw [map_sub, sub_eq_zero, eq] at de
    exact ⟨⟨E,he,de.symm.trans dd.symm⟩, (Quotient.sound (s := linEquivSetoid H) (a := D) (b := E) h : q D = q E).symm.trans hD⟩
  choose f hf using pick
  have fin : Finite (PicardZero H) := by
    apply Finite.of_injective f
    intro x y he
    apply Subtype.ext
    suffices x.val + a = y.val + a from add_right_cancel this
    rw [← hf, ← hf, he]
  let i : PicardZero H →+ PicardGroup H := { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have ex : IsShortExact i p.rangeRestrict := by
    refine ⟨fun _ _ h => Subtype.ext h, p.rangeRestrict_surjective, ?_⟩
    intro x
    constructor
    · intro h
      exact ⟨⟨x,congrArg Subtype.val h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  have m : Module.Finite ℤ p.range :=
    Module.Finite.of_injective p.range.subtype.toIntLinearMap Subtype.val_injective
  refine ⟨(ft _).mpr fin, (seq _ _ ex ((fg _).mpr m)).mpr ((fg _).mpr inferInstance), ?_⟩
  obtain ⟨z,hz⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top p.range).mp inferInstance
  obtain ⟨e,he⟩ : ∃ e, p e = z := by
    change z ∈ p.range
    rw [← hz]
    exact AddSubgroup.mem_zmultiples z
  have gen (x) : ∃ k : ℤ, k * z = p x := by
    have h : p x ∈ AddSubgroup.zmultiples z := by rw [hz]; exact ⟨x,rfl⟩
    simpa only [smul_eq_mul] using AddSubgroup.mem_zmultiples_iff.mp h
  have nz : z ≠ 0 := by
    obtain ⟨k,hk⟩ := gen (q V)
    rw [dv] at hk
    intro h
    rw [h,mul_zero] at hk
    have := pos v
    omega
  refine ⟨e, fun x => ?_⟩
  obtain ⟨k,hk⟩ := gen x
  let t : PicardZero H := ⟨x-k • e, by
    change p (x-k • e) = 0
    rw [map_sub, map_zsmul, he, smul_eq_mul, hk, sub_self]⟩
  have et : x = k • e + t.val := by change x = k • e + (x-k • e); abel
  refine ⟨k,t,et,?_⟩
  intro l s hs
  have h := congrArg p hs
  have ds : p s.val = 0 := s.property
  rw [map_add, map_zsmul, he, smul_eq_mul, ds, add_zero, ← hk] at h
  have el := mul_right_cancel₀ nz h.symm
  subst l
  exact ⟨rfl,Subtype.ext (add_left_cancel (hs.symm.trans et))⟩
