import OMAStatements.S_mo_59017
import Mathlib

/-!
Expand the differentials and subtract local primitives to obtain invariant corrections.
Bilinearity and equivariance give explicit primitives for both boundary cases of the cup product.
-/

open OMA.S_mo_59017 in
theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro G _ J P V _ _
    have a (v : V) (g h : G) : d1 (d0 v) g h = 0 := by
      simp only [d1, d0, smul_sub, mul_smul]
      abel
    have b (u : G → V) (g h k : G) : d2 (d1 u) g h k = 0 := by
      simp only [d2, d1, smul_add, smul_sub, mul_smul, mul_assoc]
      abel
    refine ⟨a,b,fun v => ⟨a v,fun _ _ => sub_self _⟩,fun x => ⟨b x.1,?_⟩⟩
    intro j p q
    simp only [d2c, d1c, d1, Subgroup.coe_mul, smul_sub, mul_smul]
    abel
  · intro G _ J P V _ _ c hc
    constructor
    · simp [IsZ1c, d1c, d1, hc]
    · simp [IsB1c, d0c, d0, eq_comm (a := (0 : V)), sub_eq_zero]
  · intro G _ J P V _ _ x hx
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨fun j => x.2 j - v, ?_, v,hv,fun j => sub_sub_cancel _ _⟩
      intro j p
      have e := hx.2 j p
      simp only [d1c, hv, d0] at e
      rw [smul_sub]
      rw [← sub_eq_zero, ← neg_zero, ← e]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
      abel
    · rintro ⟨_,_,v,hv,_⟩
      exact ⟨v,hv⟩
  · intro G _ J P V _ _ u hu
    constructor
    · rintro ⟨v,h⟩
      exact ⟨hu, fun j => ⟨v j,fun p => sub_eq_zero.mp (h.2 j p)⟩⟩
    · rintro ⟨_,h⟩
      choose v hv using h
      exact ⟨v,hu,fun j p => sub_eq_zero.mpr (hv j p)⟩
  · intro G _ J P V _ _
    constructor
    · intro α h
      refine ⟨by simp [IsZ2c, d2c, d2, h], ?_⟩
      constructor
      · rintro ⟨⟨u,v⟩,hu,hv⟩
        refine ⟨u,fun g k => (hu g k).symm,fun j => ⟨v j,?_⟩⟩
        intro p
        simp only [d1c] at hv
        rw [hv j p]
        exact sub_sub_cancel _ _
      · rintro ⟨u,hu,h⟩
        choose v hv using h
        refine ⟨(u,v),fun g k => (hu g k).symm,?_⟩
        intro j p
        simp only [d1c, ← hv j p, sub_sub_cancel]
    · intro y hy
      constructor
      · rintro ⟨u,hu⟩
        refine ⟨fun j p => y.2 j p - u p.val, ?_, (u,fun _ => 0),hu,?_⟩
        · intro j p q
          have e := hy.2 j p q
          simp only [d2c,hu,d1] at e
          simp only [Subgroup.coe_mul,smul_sub]
          rw [← neg_zero, ← e]
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
          abel
        · intro j p
          simp [d1c]
      · rintro ⟨_,_,x,hx,_⟩
        exact ⟨x.1,hx⟩
  · intro G _ J _ i j hij P V _ _ v hv ht
    refine ⟨(fun _ => 0,fun k => if i = k then v else 0),?_,?_,0,?_⟩
    · simp [IsZ1c,d1c,d1,ht]
    · rintro ⟨w,_,hw⟩
      have a := hw i
      have b := hw j
      simp [d0c,hij] at a b
      exact hv (a.trans b.symm)
    · simp [d0]
  · intro G _ J P V _ _ W _ _ U _ _ B x u
    have l (a b : V) (w : W) : B.toFun (a-b) w = B.toFun a w - B.toFun b w := by
      rw [eq_sub_iff_add_eq, ← B.map_add_left, sub_add_cancel]
    have r (a : V) (b c : W) : B.toFun a (b-c) = B.toFun a b - B.toFun a c := by
      rw [eq_sub_iff_add_eq, ← B.map_add_right, sub_add_cancel]
    have m (a b : G) (h : IsZ1 u) : u (a*b) = a • u b + u a := by
      have e := h a b
      unfold d1 at e
      rw [sub_add_eq_add_sub] at e
      exact (sub_eq_zero.mp e).symm
    have n (a b : G) (h : IsZ1 x.1) : x.1 (a*b) = a • x.1 b + x.1 a := by
      have e := h a b
      unfold d1 at e
      rw [sub_add_eq_add_sub] at e
      exact (sub_eq_zero.mp e).symm
    have z (hx : IsZ1 x.1) (hu : IsZ1 u) : IsZ2 (cup1 B x.1 u) := by
      intro a b c
      simp only [d2,cup1,n a b hx,m b c hu,← B.map_smul,mul_smul,
        smul_add,B.map_add_left,B.map_add_right]
      abel
    refine ⟨z,?_,?_,?_⟩
    · intro hx hu
      refine ⟨z hx.1 hu,?_⟩
      intro j p q
      have e : x.1 p.val = p.val • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
      simp only [d2c,cup1c,cup1,e,l,Subgroup.coe_mul,m _ _ hu,← B.map_smul,B.map_add_right]
      abel
    · rintro ⟨v,hv,hj⟩ hu
      refine ⟨(fun a => B.toFun v (u a),fun _ => 0),?_,?_⟩
      · intro a b
        simp only [cup1c,cup1,hv,d0c,d0,d1c,d1,l,m a b hu,← B.map_smul,B.map_add_right]
        abel
      · intro j p
        simp [cup1c,hj,d0c,d1c]
    · rintro hx ⟨w,hw⟩
      refine ⟨(fun a => -B.toFun (x.1 a) (a • w),fun j => -B.toFun (x.2 j) w),?_,?_⟩
      · intro a b
        simp only [cup1c,cup1,hw,d0,d1c,d1,n a b hx.1,smul_sub,smul_neg,
          mul_smul,← B.map_smul,B.map_add_left,r]
        abel
      · intro j p
        have e : x.1 p.val = p.val • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        simp only [cup1c,hw,d0,d1c,e,l,r,smul_neg,← B.map_smul]
        abel
