import OMAStatements.S_mo_306116
import Mathlib

/-!
Descend the differential and inclusion to quotients. Test closedness on symplectic triples and interpolate at arbitrarily many points.
-/

open OMA.S_mo_306116 in
theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  constructor
  · intro Ω _ _ d w dd rule ω closed k
    have exactD (a : Ω k) : d k a ∈ omegaSubmodule d w ω (k+1) := by
      refine ⟨w a ω,?_⟩
      have h := rule k 2 a ω
      rw [closed,map_zero,smul_zero,add_zero] at h
      exact h.symm
    let A := omegaSubmodule d w ω k
    let C := omegaCocycles d w ω (k+1)
    let K := LinearMap.ker (d (k+1))
    let B := (omegaCoboundaries d w ω k).comap C.subtype
    let R := (LinearMap.range (d k)).comap K.subtype
    let S := LinearMap.ker (d k) ⊔ A
    let D : Ω k →ₗ[ℝ] C := (d k).codRestrict C (fun a => ⟨exactD a,dd k a⟩)
    let I : C →ₗ[ℝ] K := Submodule.inclusion (show C ≤ K from inf_le_right)
    have ker (a : Ω k) : B.mkQ (D a) = 0 ↔ a ∈ S := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_sup]
      change (∃ x ∈ A, d k x = d k a) ↔ _
      constructor
      · rintro ⟨x,hx,e⟩
        exact ⟨a-x,by rw [LinearMap.mem_ker,map_sub,e,sub_self],x,hx,sub_add_cancel _ _⟩
      · rintro ⟨y,hy,x,hx,rfl⟩
        rw [LinearMap.mem_ker] at hy
        exact ⟨x,hx,by rw [map_add,hy,zero_add]⟩
    let i := S.liftQ (B.mkQ.comp D) (fun a h => (ker a).mpr h)
    let p := B.liftQ (R.mkQ.comp I) (by
      rintro x ⟨a,_,e⟩
      change R.mkQ (I x) = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨a,e⟩)
    refine ⟨fun a _ => exactD a,i,p,?_,?_,fun a => rfl,?_⟩
    · apply (injective_iff_map_eq_zero i).mpr
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ a =>
        intro h
        exact (Submodule.Quotient.mk_eq_zero S).mpr ((ker a).mp h)
    · apply le_antisymm
      · rintro _ ⟨v,rfl⟩
        induction v using Submodule.Quotient.induction_on with
        | _ a =>
          change R.mkQ (I (D a)) = 0
          rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
          exact ⟨a,rfl⟩
      · intro v
        induction v using Submodule.Quotient.induction_on with
        | _ x =>
          intro h
          change R.mkQ (I x) = 0 at h
          rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
          obtain ⟨a,e⟩ := h
          have l : D a = x := Subtype.ext e
          exact ⟨S.mkQ a,show B.mkQ (D a) = B.mkQ x by rw [l]⟩
    · intro c
      constructor
      · rintro ⟨v,rfl⟩
        induction v using Submodule.Quotient.induction_on with
        | _ x =>
          intro a e
          change R.mkQ a = R.mkQ (I x) at e
          obtain ⟨b,hb⟩ := (Submodule.Quotient.eq R).mp e
          change d k b = a.val - x.val at hb
          change a.val ∈ omegaSubmodule d w ω (k+1)
          rw [← sub_add_cancel a.val x.val,← hb]
          exact Submodule.add_mem _ (exactD b) x.property.1
      · intro h
        induction c using Submodule.Quotient.induction_on with
        | _ a => exact ⟨B.mkQ ⟨a.val,h a rfl,a.property⟩,rfl⟩
  have const : omega0R4 ≤ constSmoothFunR4 := by
    rintro g ⟨β,hβ,e⟩
    have dg : Differentiable ℝ g.val :=
      (show ContDiff ℝ ⊤ g.val from g.property).differentiable (by simp)
    apply is_const_of_fderiv_eq_zero dg
    intro x
    have h := extDeriv_extDeriv_apply (hβ.contDiffAt (x := x)) (by simp)
    rw [e] at h
    let L := fderiv ℝ g.val x
    let W := fun a b : R4 => a 0*b 1-a 1*b 0+(a 2*b 3-a 3*b 2)
    have test (u v w : R4) : L u*W v w - L v*W u w + L w*W u v = 0 := by
      have t := congrArg (fun z : R4 [⋀^Fin 3]→L[ℝ] ℝ => z ![u,v,w]) h
      simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ((dg x).hasFDerivAt.smul_const stdSympForm).fderiv,Fin.sum_univ_succ,
        Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.val_zero,Fin.val_succ,
        pow_zero,pow_succ,neg_mul,one_mul,neg_neg,one_smul,neg_smul] at t
      change L u*W v w + (-(L v*W u w) + L w*W u v) = 0 at t
      linarith
    let a : R4 := ![1,0,0,0]
    let b : R4 := ![0,1,0,0]
    let c : R4 := ![0,0,1,0]
    let d : R4 := ![0,0,0,1]
    have ha := test a c d
    have hb := test b c d
    change L a*(0*0-0*0+(1*1-0*0)) - L c*(1*0-0*0+(0*1-0*0)) +
      L d*(1*0-0*0+(0*0-0*1)) = 0 at ha
    change L b*(0*0-0*0+(1*1-0*0)) - L c*(0*0-1*0+(0*1-0*0)) +
      L d*(0*0-1*0+(0*0-0*1)) = 0 at hb
    norm_num at ha hb
    ext v
    have t := test v a b
    rw [show L a = 0 from ha,show L b = 0 from hb] at t
    rw [zero_mul,zero_mul,sub_zero,add_zero] at t
    change L v*(1*1-0*0+(0*0-0*0)) = 0 at t
    norm_num at t
    exact t
  refine ⟨fun g h => const h,?_⟩
  rw [sup_eq_left.mpr const]
  intro hf
  let Q := constSmoothFunR4.mkQ
  let n := Module.finrank ℝ (smoothFunR4 ⧸ constSmoothFunR4) + 1
  let p := fun i : Fin n => fun x : R4 =>
    (x 0 + 1) * ∏ j ∈ Finset.univ.erase i, (x 0 - (j.val : ℝ))
  have smooth (i) : p i ∈ smoothFunR4 := by
    change ContDiff ℝ ⊤ (p i)
    unfold p
    fun_prop
  let F := fun i => (⟨p i,smooth i⟩ : smoothFunR4)
  have li : LinearIndependent ℝ (fun i => Q (F i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a h i
    have hz : Q (∑ j, a j • F j) = 0 := by rw [map_sum]; simpa only [map_smul] using h
    have m := (Submodule.Quotient.mk_eq_zero constSmoothFunR4).mp hz
    let z := fun t : ℝ => fun _ : Fin 4 => t
    have eq := m (z i.val) (z (-1))
    change (∑ j, a j • F j : smoothFunR4).val (z i.val) = _ at eq
    simp [F,Finset.sum_apply,p,z] at eq
    rw [Finset.sum_eq_single i] at eq
    · have hp : (∏ j ∈ Finset.univ.erase i, ((i.val : ℝ)-j.val)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from
          fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e.symm)))
      have hi : (i.val:ℝ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero hi hp)
    · intro j _ hj
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩)
        (by simp),mul_zero,mul_zero]
    · simp
  have h := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h
