import OMAStatements.S_mo_451883
import Mathlib

/-!
Compare splittings by their pointwise quotient in the kernel.
Average all translates of the given splitting in these additive coordinates.
A shear on the two-dimensional space over the field of two elements obstructs splitting.
-/

open OMA.S_mo_451883 in
theorem OMA.solution : type_of% @OMA.S_mo_451883.main := by
  have criterion :
      ∀ {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
        (a : G → A → A) (e : G → E → E) (r : G → R → R)
        (i : A → E) (p : E → R) (s : R → E),
        IsEquivExt a e r i p → IsSplitting p s →
        ∃ (ρ : R → A → A) (c : G → R → A),
          (∀ x b, i (ρ x b) = s x * i b * (s x)⁻¹) ∧
          (∀ h x, i (c h x) = e h (s x) * (s (r h x))⁻¹) ∧
          IsAddGroupAct ρ ∧
          (∀ h x y, c h (x * y) = c h x + ρ (r h x) (c h y)) ∧
          (∀ h k x, c (h * k) x = a h (c k x) + c h (r k x)) ∧
          ((∃ t, IsEquivSplitting e r p t) ↔
            ∃ d, IsOneCocycle ρ d ∧ ∀ h x, c h x = d (r h x) - a h (d x)) := by
    intro G A E R _ _ _ _ a e r i p s H S
    obtain ⟨_,he,hr,hi,inj,hp,ker,ha,pe⟩ := H
    obtain ⟨hs,ps⟩ := S
    have pi (b) := (ker (i b)).mpr ⟨b,rfl⟩
    have pinv (x) : p x⁻¹ = (p x)⁻¹ := by
      have h1 : p 1 = 1 := by simpa using (hp 1 1).symm
      apply mul_left_cancel (a := p x)
      rw [← hp, mul_inv_cancel, h1, mul_inv_cancel]
    have hρ (x : R) (b : A) : ∃ z, i z = s x * i b * (s x)⁻¹ :=
      (ker _).mp (by rw [hp,hp,pinv,pi,mul_one,mul_inv_cancel])
    have hc (h : G) (x : R) : ∃ z, i z = e h (s x) * (s (r h x))⁻¹ :=
      (ker _).mp (by rw [hp,pinv,pe,ps,ps,mul_inv_cancel])
    choose ρ hρ using hρ
    choose c hc using hc
    have h1 : s 1 = 1 := by simpa using (hs 1 1).symm
    refine ⟨ρ,c,hρ,hc,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro b
      apply inj
      simp [hρ,h1]
    · intro x y b
      apply inj
      rw [hρ,hρ,hρ,hs]
      group
    · intro x b d
      apply inj
      rw [hρ,hi,hi,hρ,hρ]
      group
    · intro h x y
      apply inj
      rw [hc,hi,hρ,hc,hc,hr.2.2,hs,hs,he.2.2]
      group
    · intro h k x
      apply inj
      rw [hc,hi,ha,hc,hc,he.2.1,hr.2.1,he.2.2]
      have invE (z) : e h z⁻¹ = (e h z)⁻¹ := by
        have ez : e h 1 = 1 := by simpa using (he.2.2 h 1 1).symm
        apply mul_left_cancel (a := e h z)
        rw [← he.2.2,mul_inv_cancel,ez,mul_inv_cancel]
      rw [invE]
      group
    · constructor
      · rintro ⟨t,⟨ht,pt⟩,et⟩
        have hd (x) : ∃ z, i z = t x * (s x)⁻¹ :=
          (ker _).mp (by rw [hp,pinv,pt,ps,mul_inv_cancel])
        choose d hd using hd
        refine ⟨d,?_,?_⟩
        · intro x y
          apply inj
          rw [hd,hi,hρ,hd,hd,ht,hs]
          group
        · intro h x
          rw [eq_sub_iff_add_eq,add_comm]
          apply inj
          rw [hi,ha,hc,hd,hd,et,he.2.2]
          have ez : e h 1 = 1 := by simpa using (he.2.2 h 1 1).symm
          rw [mul_assoc, ← mul_assoc (e h (s x)⁻¹), ← he.2.2, inv_mul_cancel, ez, one_mul]
      · rintro ⟨d,hd,ed⟩
        refine ⟨fun x => i (d x) * s x, ⟨?_,?_⟩,?_⟩
        · intro x y
          dsimp only
          rw [hd,hi,hρ,hs]
          group
        · intro x
          rw [hp,pi,ps,one_mul]
        · intro h x
          have eq := (eq_sub_iff_add_eq.mp (ed h x))
          rw [add_comm] at eq
          dsimp only
          rw [← eq,hi,ha,hc,he.2.2]
          group
  refine ⟨criterion, ?_, ?_⟩
  · intro G A E R _ _ _ _ _ a e r i p s H S
    rintro ⟨div,hd,dh⟩
    obtain ⟨ρ,c,_,_,act,cx,cg,iffS⟩ := criterion a e r i p s H S
    let C (x : R) (h : G) := c h (r h⁻¹ x)
    let d (x : R) := div (∑ h, C x h)
    have nd (x) : Fintype.card G • d x = ∑ h, C x h := hd _
    have inj : Function.Injective (fun b : A => Fintype.card G • b) :=
      Function.LeftInverse.injective (show Function.LeftInverse div _ from dh)
    have hr := H.2.2.1
    let ρ' (x : R) : A →+ A := AddMonoidHom.mk' (ρ x) (act.2.2 x)
    let a' (h : G) : A →+ A := AddMonoidHom.mk' (a h) (H.1.2.2 h)
    apply iffS.mpr
    refine ⟨d, ?_, ?_⟩
    · intro x y
      apply inj
      change Fintype.card G • d (x*y) = Fintype.card G • (d x + ρ' x (d y))
      rw [smul_add, ← map_nsmul, nd, nd, nd, map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold C
      rw [hr.2.2,cx,← hr.2.1,mul_inv_cancel,hr.1]
      rfl
    · intro h x
      rw [eq_sub_iff_add_eq,add_comm]
      apply inj
      change Fintype.card G • (a' h (d x) + c h x) = Fintype.card G • d (r h x)
      rw [smul_add, ← map_nsmul, nd, nd, map_sum]
      have shift : (∑ k, C (r h x) (h * k)) = ∑ k, C (r h x) k :=
        Equiv.sum_comp (Equiv.mulLeft h) (C (r h x))
      rw [← shift, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold C
      rw [cg,mul_inv_rev,← hr.2.1,inv_mul_cancel_right,← hr.2.1,mul_inv_cancel,hr.1]
      rfl
  · let T := Multiplicative (ZMod 2)
    let shear (g : T) (x : T × T) : T × T :=
      (Multiplicative.ofAdd (x.1.toAdd + g.toAdd * x.2.toAdd), x.2)
    let i (a : ZMod 2) : T × T := (Multiplicative.ofAdd a,1)
    refine ⟨T,ZMod 2,T × T,T,inferInstance,inferInstance,inferInstance,inferInstance,
      fun _ b => b,shear,fun _ x => x,i,Prod.snd,?_,?_,?_⟩
    · refine ⟨⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,
        ⟨?_,?_,?_⟩,⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,?_,?_,
        fun _ _ => rfl,?_,?_,fun _ _ => rfl⟩
      · intro x
        simp [shear]
      · intro g h x
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change x.1.toAdd + (g.toAdd + h.toAdd) * x.2.toAdd =
            x.1.toAdd + h.toAdd * x.2.toAdd + g.toAdd * x.2.toAdd
          ring
        · rfl
      · intro g x y
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change x.1.toAdd + y.1.toAdd + g.toAdd * (x.2.toAdd + y.2.toAdd) =
            (x.1.toAdd + g.toAdd * x.2.toAdd) + (y.1.toAdd + g.toAdd * y.2.toAdd)
          ring
        · rfl
      · intro a b
        exact Prod.ext rfl (one_mul _).symm
      · intro a b h
        exact congrArg (fun x : T × T => x.1.toAdd) h
      · rintro ⟨x,y⟩
        constructor
        · intro h
          exact ⟨x.toAdd,Prod.ext rfl h.symm⟩
        · rintro ⟨b,hb⟩
          exact (congrArg Prod.snd hb).symm
      · intro g b
        simp [shear,i]
    · exact ⟨fun x => (1,x), fun _ _ => Prod.ext (one_mul _).symm rfl,fun _ => rfl⟩
    · rintro ⟨t,⟨_,pt⟩,et⟩
      let u : T := Multiplicative.ofAdd 1
      have h := congrArg (fun x : T × T => x.1.toAdd) (et u u)
      change (t u).1.toAdd = (t u).1.toAdd + u.toAdd * (t u).2.toAdd at h
      change ∀ x, (t x).2 = x at pt
      rw [pt] at h
      simp [u] at h
