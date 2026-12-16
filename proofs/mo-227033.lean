import OMAStatements.S_mo_227033
import Mathlib

/-!
Insert the conjugating element in the three possible positions with alternating signs.
The four cocycle equations telescope. Use explicit changes of coordinates for the two extensions.
-/

open OMA.S_mo_227033 in
theorem OMA.solution : type_of% @OMA.S_mo_227033.main := by
  have pull {G H A : Type} [Group G] [Group H] [AddCommGroup A]
      (f : GrpHom H G) (a b : Cocycle3 G A) (h : Cohomologous3 a b) :
      Cohomologous3 (pullback3 f a) (pullback3 f b) := by
    obtain ⟨t, ht⟩ := h
    refine ⟨fun x y => t (f.toFun x) (f.toFun y), ?_⟩
    intro x y z
    simp only [pullback3, ht, coboundary3Fn, f.map_mul]
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro G A _ _
    refine ⟨?_, ?_, ?_, ?_, fun _ _ f => pull f, ?_⟩
    · intro t
      refine ⟨⟨coboundary3Fn t, ?_⟩, rfl⟩
      intros
      simp only [coboundary3Fn, mul_assoc]
      abel
    · intro a
      exact ⟨fun _ _ => 0, by simp [coboundary3Fn]⟩
    · rintro a b ⟨t,h⟩
      refine ⟨fun x y => -t x y, ?_⟩
      intro x y z
      rw [← neg_sub, h]
      simp only [coboundary3Fn]
      abel
    · rintro a b c ⟨t,h⟩ ⟨u,k⟩
      refine ⟨fun x y => t x y + u x y, ?_⟩
      intro x y z
      rw [← sub_add_sub_cancel _ (b.fn x y z), h, k]
      simp only [coboundary3Fn]
      abel
    · intros
      rfl
  · intro G A _ _ a c
    let f := innerAut c
    have e (x : G) : f.toFun x * c = c * x := by simp [f, innerAut, mul_assoc]
    have h : Cohomologous3 (pullback3 f a) a := by
      refine ⟨fun x y => -a.fn c x y + a.fn (f.toFun x) c y -
        a.fn (f.toFun x) (f.toFun y) c, ?_⟩
      intro x y z
      let D (i j k l : G) := a.fn j k l + a.fn i (j*k) l + a.fn i j k -
        (a.fn (i*j) k l + a.fn i j (k*l))
      have d (i j k l : G) : D i j k l = 0 := sub_eq_zero.mpr (a.cocycle i j k l)
      apply sub_eq_zero.mp
      calc
        _ = D (f.toFun x) (f.toFun y) (f.toFun z) c - D (f.toFun x) (f.toFun y) c z +
            D (f.toFun x) c y z - D c x y z := by
          simp only [D, pullback3, coboundary3Fn, f.map_mul, e]
          abel
        _ = 0 := by simp [d]
    refine ⟨h, ?_⟩
    intro H _ j k hk
    have eq : k = f.comp j := by
      cases k
      congr
      exact funext hk
    rw [eq]
    exact pull j _ _ h
  · intro K _ a b
    constructor
    · rintro ⟨p,q,h,k,e⟩
      refine ⟨fun x => ⟨q.toFun x.fst, x.snd⟩, fun x => ⟨p.toFun x.fst, x.snd⟩,
        by intro x; simp [k], by intro x; simp [h], ?_⟩
      rintro ⟨x,i⟩ ⟨y,j⟩
      cases i <;> simp [semiMul, actZ2, q.map_mul, e, h]
    · rintro ⟨c,h,e⟩
      have hc : a.toHom.toFun c = c⁻¹ := by
        calc
          _ = c⁻¹ * (c * a.toHom.toFun c) := by simp
          _ = _ := by rw [h, mul_one]
      refine ⟨fun x => ⟨if x.snd then x.fst*c else x.fst, x.snd⟩,
        fun x => ⟨if x.snd then x.fst*c⁻¹ else x.fst, x.snd⟩, ?_, ?_, fun _ => rfl, ?_⟩
      · rintro ⟨x,i⟩
        cases i <;> simp
      · rintro ⟨x,i⟩
        cases i <;> simp
      · rintro ⟨x,i⟩ ⟨y,j⟩
        cases i <;> cases j <;> simp [semiMul, actZ2, e, a.toHom.map_mul, hc, mul_assoc]
  · intro B _ res cor hr _ hc
    let r : Z12 →+ B := AddMonoidHom.mk' res hr
    have k (x : Z12) (hx : res x = 0) : (4 : ℕ) • x = 0 := by
      have hz : (12 : ℕ) • x = 0 := by cases x <;> rfl
      have hr0 : res 0 = 0 := r.map_zero
      have t := hc 0
      rw [hr0, smul_zero] at t
      have g := (hc x).symm
      rw [hx, t] at g
      rw [show 1288 = 107 * 12 + 4 by decide, add_smul, mul_smul, hz, smul_zero, zero_add] at g
      exact g
    refine ⟨k, ?_⟩
    intro x y hx hy he
    have hh : r x = r y := he
    have g := k (x-y) (show r (x-y) = 0 by rw [map_sub, hh, sub_self])
    have t : (3 : ℕ) • (x-y) = 0 := by rw [smul_sub, hx, hy, sub_self]
    rw [show 4 = 3 + 1 by decide, add_smul, t, zero_add, one_smul] at g
    exact sub_eq_zero.mp g
