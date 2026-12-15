import OMAStatements.S_mo_273960
import Mathlib

/-!
Choose a section and record the central coordinate of every element.
Its multiplication defect gives a cocycle. Pushing this cocycle forward
classifies extensions of the quotient, while a coboundary correction
gives a homomorphic section when the quotient is superperfect.
-/

open OMA.S_mo_273960 in
theorem OMA.solution : type_of% @OMA.S_mo_273960.main := by
  have vanish (G : Type) [Group G] (hp : IsPerfect G) (A : Type) [AddCommGroup A]
      (f : G → A) (hf : ∀ x y, f (x*y) = f x + f y) (g : G) : f g = 0 := by
    have h1 : f 1 = 0 := by simpa using hf 1 1
    have hi (x : G) : f x⁻¹ = -f x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hf, inv_mul_cancel, h1]
    induction hp g with
    | one => exact h1
    | comm x y => rw [hf,hf,hf,hi,hi]; abel
    | mul _ _ h k => rw [hf,h,k,add_zero]
    | inv _ h => rw [hi,h,neg_zero]
  have coords (A E G : Type) [AddCommGroup A] [Group E] [Group G]
      (p : CentralExtension A E G) :
      ∃ (s : G → E) (t : E → A) (c : cocycle2Subgroup G A),
        (∀ x, p.π (s x) = x) ∧ (∀ x, p.ι (t x) * s (p.π x) = x) ∧
        (∀ a x, t (p.ι a * x) = a + t x) ∧
        (∀ x y, t (x*y) = t x + t y + c.val (p.π x) (p.π y)) ∧
        (∀ x y, p.ι (c.val x y) * s (x*y) = s x * s y) := by
    choose s hs using p.π_surj
    have fact (x : E) : ∃ a, p.ι a * s (p.π x) = x := by
      obtain ⟨a,ha⟩ := (p.exact (x * (s (p.π x))⁻¹)).mp (by simp [hs])
      exact ⟨a,by rw [ha, inv_mul_cancel_right]⟩
    choose t ht using fact
    have pi (a : A) : p.π (p.ι a) = 1 := (p.exact _).mpr ⟨a,rfl⟩
    have trans (a : A) (x : E) : t (p.ι a * x) = a + t x := by
      apply p.ι_inj
      have cancel (x y z : E) (h : x*z = y*z) : x = y := mul_right_cancel h
      apply cancel _ _ (s (p.π x))
      have h := ht (p.ι a * x)
      rw [map_mul, pi, one_mul] at h
      rw [h,p.ι_add,mul_assoc,ht]
    let c := fun x y => t (s x * s y)
    have cs (x y : G) : p.ι (c x y) * s (x*y) = s x * s y := by
      simpa only [map_mul, hs] using ht (s x * s y)
    have tm (x y : E) : t (x*y) = t x + t y + c (p.π x) (p.π y) := by
      change _ = _ + t (s _ * s _)
      rw [← trans,p.ι_add,mul_assoc,← mul_assoc (p.ι (t y)),p.central (t y),
        mul_assoc _ (p.ι (t y)),ht,← mul_assoc,ht]
    have coc (x y z : G) : c y z - c (x*y) z + c x (y*z) - c x y = 0 := by
      have h := congrArg t (mul_assoc (s x) (s y) (s z))
      simp only [tm,map_mul,hs] at h
      calc
        _ = (t (s x) + (t (s y) + t (s z) + c y z) + c x (y*z)) -
          (t (s x) + t (s y) + c x y + t (s z) + c (x*y) z) := by abel
        _ = 0 := sub_eq_zero.mpr h.symm
    exact ⟨s,t,⟨c,coc⟩,hs,ht,trans,tm,cs⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro G _
    refine ⟨vanish G, ?_⟩
    intro h g
    let H : Subgroup G := {
      carrier := {x | InCommSubgroup x}
      one_mem' := .one
      mul_mem' := fun ha hb => InCommSubgroup.mul ha hb
      inv_mem' := fun ha => InCommSubgroup.inv ha }
    have sub : commutator G ≤ H := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro x ⟨a,b,rfl⟩
      exact InCommSubgroup.comm a b
    apply sub
    rw [← Abelianization.ker_of]
    exact h (Additive (Abelianization G)) (fun x => Additive.ofMul (Abelianization.of x))
      (fun x y => by rw [map_mul]; rfl) g
  · intro A S E B _ _ _ _ hp p
    obtain ⟨s,t,c,hs,_,tr,tm,cs⟩ := coords A S E p
    let push : (A →+ B) →+ cocycle2Subgroup E B := {
      toFun := fun f => ⟨fun x y => f (c.val x y), by
        intro x y z
        simpa only [map_sub,map_add,map_zero] using congrArg f (c.property x y z)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    let T := (QuotientAddGroup.mk' (coboundary2Subgroup E B)).comp push
    have inj : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      intro f hf
      obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (push f)).mp hf
      change ∀ x y, f (c.val x y) = b x + b y - b (x*y) at hb
      have h := vanish S hp.1 B (fun x => f (t x) + b (p.π x)) (by
        intro x y
        rw [tm,map_add,map_add,hb,map_mul]
        abel)
      ext a
      have ha := h (p.ι a * 1)
      have pi : p.π (p.ι a) = 1 := (p.exact _).mpr ⟨a,rfl⟩
      rw [tr,map_add,map_mul,pi,one_mul,add_assoc,h 1,add_zero] at ha
      exact ha
    have sur : Function.Surjective T := by
      intro q
      obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary2Subgroup E B) q
      let D : cocycle2Subgroup S B := ⟨fun x y => d.val (p.π x) (p.π y), by
        intro x y z
        simpa only [map_mul] using d.property (p.π x) (p.π y) (p.π z)⟩
      obtain ⟨b,hb⟩ := hp.2 B D
      change ∀ x y, d.val (p.π x) (p.π y) = b x + b y - b (x*y) at hb
      have shift (a : A) (x : S) : b (p.ι a * x) = b (p.ι a) - b 1 + b x := by
        have h := hb (p.ι a) x
        rw [show p.π (p.ι a) = 1 from (p.exact _).mpr ⟨a,rfl⟩,
          ← map_one p.π,hb,one_mul,add_sub_cancel_right] at h
        rw [h]
        abel
      let f : A →+ B := AddMonoidHom.mk' (fun a => b 1 - b (p.ι a)) (by
        intro a a'
        rw [p.ι_add,shift]
        abel)
      refine ⟨f, ?_⟩
      change QuotientAddGroup.mk' (coboundary2Subgroup E B) (push f) = _
      rw [← sub_eq_zero, ← map_sub]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨fun x => -b (s x), ?_⟩
      intro x y
      change b 1 - b (p.ι (c.val x y)) - d.val x y = _
      have h := hb (s x) (s y)
      rw [hs,hs,← cs,shift] at h
      rw [h, sub_neg_eq_add]
      abel_nf
      ac_rfl
    exact ⟨(AddEquiv.ofBijective T ⟨inj,sur⟩).symm⟩
  · intro A E G _ _ _ hp p
    obtain ⟨s,t,c,hs,ht,tr,tm,cs⟩ := coords A E G p
    obtain ⟨b,hb⟩ := hp.2 A c
    let r := fun x => t x + b (p.π x)
    have rm (x y : E) : r (x*y) = r x + r y := by
      unfold r
      rw [tm,hb,map_mul]
      abel
    have pi (a : A) : p.π (p.ι a) = 1 := (p.exact _).mpr ⟨a,rfl⟩
    have rt (a : A) (x : E) : r (p.ι a * x) = a + r x := by
      unfold r
      rw [tr,map_mul,pi,one_mul,add_assoc]
    have det (x y : E) (h : r x = r y) (e : p.π x = p.π y) : x = y := by
      unfold r at h
      rw [e] at h
      exact (ht x).symm.trans (by rw [add_right_cancel h,e,ht])
    let u : G →* E := MonoidHom.mk' (fun x => p.ι (-b x) * s x) (by
      intro x y
      rw [mul_assoc, ← mul_assoc (s x), ← p.central, mul_assoc (p.ι (-b y)), ← cs,
        ← mul_assoc, ← p.ι_add, ← mul_assoc, ← p.ι_add, hb]
      congr 2
      abel)
    have hu (x : G) : p.π (u x) = x := by
      change p.π (p.ι _ * s x) = x
      rw [map_mul,pi,one_mul,hs]
    have ru (v : G →* E) (x : G) : r (v x) = 0 :=
      vanish G hp.1 A (fun z => r (v z)) (fun a b => by rw [map_mul,rm]) x
    refine ⟨⟨u,hu,?_⟩,?_,?_,?_⟩
    · intro v hv
      exact MonoidHom.ext fun x => det _ _ ((ru v x).trans (ru u x).symm) ((hv x).trans (hu x).symm)
    · let F : E →* Multiplicative A × G := MonoidHom.mk'
        (fun x => (Multiplicative.ofAdd (r x), p.π x)) (by
          intro x y
          rw [rm,map_mul]
          rfl)
      refine ⟨MulEquiv.ofBijective F ⟨fun x y h => det x y
        (congrArg (fun z => Multiplicative.toAdd z.1) h) (congrArg Prod.snd h), ?_⟩⟩
      rintro ⟨a,x⟩
      refine ⟨p.ι a.toAdd * u x, ?_⟩
      apply Prod.ext
      · change Multiplicative.ofAdd (r (p.ι a.toAdd * u x)) = a
        rw [rt,ru,add_zero]
        rfl
      · change p.π (p.ι a.toAdd * u x) = x
        rw [map_mul,pi,one_mul,hu]
    · rintro ⟨a,ha⟩ he
      have h := vanish E he A r rm
      have e := h (p.ι a * 1)
      rw [rt,h 1,add_zero] at e
      exact ha e
    · intro F
      let _ := F.instAddCommGroup E
      let _ := F.instAddCommGroup G
      let P := F.map p.π
      let U := F.map u
      have sec (x : F.obj G) : P (U x) = x := by
        unfold P U
        rw [← F.map_comp, show p.π.comp u = MonoidHom.id G from MonoidHom.ext hu,F.map_id]
      constructor
      · let L : (F.obj G × P.ker) →+ F.obj E := AddMonoidHom.mk'
          (fun z => U z.1 + z.2.val) (by
            intro a b
            change U (a.1+b.1) + (a.2.val+b.2.val) = _
            rw [map_add]
            exact add_add_add_comm _ _ _ _)
        have proj (z : F.obj G × P.ker) : P (L z) = z.1 := by
          change P (U z.1 + z.2.val) = _
          rw [map_add,sec,show P z.2.val = 0 from z.2.property,add_zero]
        refine ⟨(AddEquiv.ofBijective L ⟨?_,?_⟩).symm⟩
        · intro x y h
          have e := (proj x).symm.trans ((congrArg P h).trans (proj y))
          change U x.1 + x.2.val = U y.1 + y.2.val at h
          rw [e] at h
          exact Prod.ext e (Subtype.ext (add_left_cancel h))
        · intro x
          refine ⟨(P x,⟨x - U (P x),by rw [AddMonoidHom.mem_ker,map_sub,sec,sub_self]⟩),?_⟩
          change U (P x) + (x - U (P x)) = x
          abel
      · rintro ⟨v,hv⟩
        exact ⟨U v,fun h => hv (by rw [← sec v,h,map_zero])⟩
  · unfold Function.Surjective
    decide +kernel
