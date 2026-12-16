import OMAStatements.S_mo_319308
import Mathlib

/-!
Use the Leibniz rule on primitives and construct the twisted module componentwise.
For the example take integers in every even degree with zero differential.
Twisting by the unit makes every degree two cycle a boundary.
-/

open OMA.S_mo_319308 in
theorem OMA.solution : type_of% @OMA.S_mo_319308.main := by
  have maps {X Y : Type} (z : X) (a : X → X → X) (n : X → X)
      (zz : a z z = z) (nn : ∀ x, a (n x) x = z)
      (w : Y) (b : Y → Y → Y) (m : Y → Y)
      (ass : ∀ x y t, b (b x y) t = b x (b y t))
      (zl : ∀ x, b w x = x) (zr : ∀ x, b x w = x)
      (neg : ∀ x, b (m x) x = w) (f : X → Y)
      (hf : ∀ x y, f (a x y) = b (f x) (f y)) :
      f z = w ∧ ∀ x, f (n x) = m (f x) := by
    have can (x y t : Y) (h : b x y = b x t) : y = t := by
      have u := congrArg (b (m x)) h
      rwa [← ass, ← ass, neg, zl, zl] at u
    have h : f z = w := can (f z) _ _ (by rw [← hf, zz, zr])
    have inv (x : Y) : b x (m x) = w := can (m x) _ _ (by rw [← ass, neg, zl, zr])
    refine ⟨h, fun x => ?_⟩
    calc
      _ = b (f (n x)) (b (f x) (m (f x))) := by rw [inv, zr]
      _ = _ := by rw [← ass, ← hf, nn, h, zl]
  have sm (S : CDGA) := maps S.zero S.add S.neg (S.zero_add _) S.neg_add_cancel
    S.zero S.add S.neg S.add_assoc S.zero_add S.add_zero S.neg_add_cancel
  have dz (S : CDGA) := (sm S S.d S.d_add).1
  have mz (S : CDGA) (x : S.carrier) := (sm S (S.mul x) (S.left_distrib x)).1
  have zm (S : CDGA) (x : S.carrier) :=
    sm S (fun a => S.mul a x) (fun a b => S.right_distrib a b x)
  have dn (S : CDGA) : S.d S.one = S.zero := by
    have h := S.leibniz S.one S.one
    rw [S.one_mul, S.mul_one, S.eps_one, S.one_mul] at h
    have v := congrArg (S.add (S.neg (S.d S.one))) h
    rw [← S.add_assoc, S.neg_add_cancel, S.zero_add] at v
    exact v.symm
  have swap (S : CDGA) (a b c : S.carrier) :
      S.add (S.add a b) c = S.add (S.add a c) b := by
    rw [S.add_assoc, S.add_comm b, ← S.add_assoc]
  have cyc (S : CDGA) (M N : DGModule S) (f : DGModHom M N) (n : Nat) :
      ∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x) := by
    have h := maps M.zero M.add M.neg (M.zero_add _) M.neg_add_cancel
      N.zero N.add N.neg N.add_assoc N.zero_add N.add_zero N.neg_add_cancel f.toFun f.map_add
    exact fun x hx => ⟨f.map_homog _ _ hx.1, by rw [← f.map_d, hx.2, h.1]⟩
  have square (S : CDGA) (e : S.carrier) (he : S.d e = S.zero)
      (x : S.carrier × S.carrier) :
      twistedS1Diff S e (twistedS1Diff S e x) = (S.zero, S.zero) := by
    simp only [twistedS1Diff, S.d_add, S.d_sq, S.leibniz, S.d_eps, he, mz,
      S.zero_add, S.add_zero, (zm S e).2, S.neg_add_cancel]
  let bundle (S : CDGA) (e : S.carrier) (h : S.IsHomog 2 e) (he : S.d e = S.zero) :
      DGModule S := {
    carrier := S.carrier × S.carrier
    zero := (S.zero, S.zero)
    add := fun x y => (S.add x.1 y.1, S.add x.2 y.2)
    neg := fun x => (S.neg x.1, S.neg x.2)
    smul := fun r x => (S.mul r x.1, S.mul r x.2)
    d := twistedS1Diff S e
    IsHomog := twistedS1Homog S
    add_assoc := by intros; simp only [S.add_assoc]
    zero_add := by intros; simp only [S.zero_add]
    add_zero := by intros; simp only [S.add_zero]
    add_comm := by intros; simp only [S.add_comm]
    neg_add_cancel := by intros; simp only [S.neg_add_cancel]
    smul_add := by intros; simp only [S.left_distrib]
    add_smul := by intros; simp only [S.right_distrib]
    mul_smul := by intros; simp only [S.mul_assoc]
    one_smul := by intros; simp only [S.one_mul]
    d_add := by
      intro x y
      simp only [twistedS1Diff, S.d_add, S.eps_add, S.right_distrib]
      rw [← S.add_assoc, swap S (S.d x.1) (S.d y.1), S.add_assoc]
    d_sq := square S e he
    leibniz := by
      intro r x
      simp only [twistedS1Diff, S.leibniz, S.eps_mul, S.mul_assoc, S.left_distrib, S.add_assoc]
    zero_homog := by
      intro n
      refine ⟨S.zero_homog _, ?_⟩
      cases n with
      | zero => exact .inl ⟨rfl, rfl⟩
      | succ k => exact .inr ⟨k, rfl, S.zero_homog _⟩
    add_homog := by
      rintro n x y ⟨a,b⟩ ⟨c,d⟩
      refine ⟨S.add_homog _ _ _ a c, ?_⟩
      rcases b with ⟨rfl,b⟩ | ⟨k,rfl,b⟩
      · rcases d with ⟨_,d⟩ | ⟨j,hj,_⟩
        · exact .inl ⟨rfl, by rw [b,d,S.zero_add]⟩
        · omega
      · rcases d with ⟨hd,_⟩ | ⟨j,hj,d⟩
        · omega
        · cases Nat.succ.inj hj
          exact .inr ⟨k,rfl,S.add_homog _ _ _ b d⟩
    neg_homog := by
      rintro n x ⟨a,b⟩
      refine ⟨S.neg_homog _ _ a, ?_⟩
      rcases b with ⟨rfl,b⟩ | ⟨k,rfl,b⟩
      · exact .inl ⟨rfl, by rw [b, ← S.add_zero (S.neg S.zero), S.neg_add_cancel]⟩
      · exact .inr ⟨k,rfl,S.neg_homog _ _ b⟩
    smul_homog := by
      rintro p q r x hr ⟨a,b⟩
      refine ⟨S.mul_homog _ _ _ _ hr a, ?_⟩
      rcases b with ⟨rfl,b⟩ | ⟨k,rfl,b⟩
      · rw [b, mz]
        cases p with
        | zero => exact .inl ⟨rfl,rfl⟩
        | succ k => exact .inr ⟨k,rfl,S.zero_homog _⟩
      · exact .inr ⟨p+k,rfl,S.mul_homog _ _ _ _ hr b⟩
    d_homog := by
      rintro n x ⟨a,b⟩
      simp only [twistedS1Diff, twistedS1Homog]
      rcases b with ⟨rfl,b⟩ | ⟨k,rfl,b⟩
      · rw [b, S.eps_zero, (zm S e).1, S.add_zero, dz]
        exact ⟨S.d_homog _ _ a, .inr ⟨0,rfl,S.zero_homog _⟩⟩
      · have u : S.IsHomog k (S.eps x.2) := by
          rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
          · rwa [S.eps_homog_even _ _ hk b]
          · rw [S.eps_homog_odd _ _ hk b]
            exact S.neg_homog _ _ b
        exact ⟨S.add_homog _ _ _ (S.d_homog _ _ a) (S.mul_homog k 2 _ _ u h),
          .inr ⟨k+1,rfl,S.d_homog _ _ b⟩⟩ }
  have spec (S : CDGA) (e : S.carrier) (h : S.IsHomog 2 e) (he : S.d e = S.zero) :
      IsTwistedS1Bundle S e (bundle S e h he) :=
    ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S M N f n
    have h := maps M.zero M.add M.neg (M.zero_add _) M.neg_add_cancel
      N.zero N.add N.neg N.add_assoc N.zero_add N.add_zero N.neg_add_cancel f.toFun f.map_add
    have bd : ∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x) := by
      rintro x ⟨a,b⟩
      refine ⟨f.map_homog _ _ a, ?_⟩
      rcases b with ⟨u,rfl⟩ | ⟨k,u,y,v,rfl⟩
      · exact .inl ⟨u,h.1⟩
      · exact .inr ⟨k,u,_,f.map_homog _ _ v,(f.map_d y).symm⟩
    refine ⟨cyc S M N f n, bd, ?_⟩
    rintro x y ⟨a,b,c⟩
    have u := bd _ c
    rw [f.map_add, h.2] at u
    exact ⟨cyc S M N f n _ a, cyc S M N f n _ b, u⟩
  · intro S M p q a b x y
    rintro ⟨ha,hb,ab⟩ ⟨hx,hy,xy⟩
    have mm := maps M.zero M.add M.neg (M.zero_add _) M.neg_add_cancel
      M.zero M.add M.neg M.add_assoc M.zero_add M.add_zero M.neg_add_cancel
    have l (r : S.carrier) := mm (M.smul r) (M.smul_add r)
    have r (v : M.carrier) := maps S.zero S.add S.neg (S.zero_add _) S.neg_add_cancel
      M.zero M.add M.neg M.add_assoc M.zero_add M.add_zero M.neg_add_cancel
      (fun t => M.smul t v) (fun t u => M.add_smul t u v)
    have cc (t v) (ht : IsCDGACocycle S p t) (hv : IsModCocycle M q v) :
        IsModCocycle M (p+q) (M.smul t v) := by
      refine ⟨M.smul_homog _ _ _ _ ht.1 hv.1, ?_⟩
      rw [M.leibniz, ht.2, hv.2, (r v).1, (l _).1, M.zero_add]
    have z : IsModCoboundary M (p+q) M.zero := by
      refine ⟨M.zero_homog _, ?_⟩
      cases p+q with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ k => exact .inr ⟨k,rfl,_,M.zero_homog _,(mm M.d M.d_add).1⟩
    have u : IsModCoboundary M (p+q) (M.smul (S.add a (S.neg b)) x) := by
      rcases ab.2 with ⟨_,h⟩ | ⟨k,h,t,ht,dt⟩
      · rw [h, (r x).1]
        exact z
      refine ⟨M.smul_homog _ _ _ _ ab.1 hx.1,
        .inr ⟨k+q, by omega, _, M.smul_homog _ _ _ _ ht hx.1, ?_⟩⟩
      rw [M.leibniz, hx.2, (l _).1, M.add_zero, dt]
    have v : IsModCoboundary M (p+q) (M.smul b (M.add x (M.neg y))) := by
      rcases xy.2 with ⟨_,h⟩ | ⟨k,h,t,ht,dt⟩
      · rw [h, (l b).1]
        exact z
      have be : S.IsHomog p (S.eps b) := by
        rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp | hp
        · rw [S.eps_homog_even _ _ hp hb.1]
          exact hb.1
        · rw [S.eps_homog_odd _ _ hp hb.1]
          exact S.neg_homog _ _ hb.1
      refine ⟨M.smul_homog _ _ _ _ hb.1 xy.1,
        .inr ⟨p+k, by omega, _, M.smul_homog _ _ _ _ be ht, ?_⟩⟩
      rw [M.leibniz, S.d_eps, hb.2, S.eps_zero, (r t).2, (r t).1,
        ← M.add_zero (M.neg M.zero), M.neg_add_cancel, M.zero_add, S.eps_invol, dt]
    refine ⟨cc _ _ ha hx, cc _ _ hb hy, ?_⟩
    have plus (s t) (hs : IsModCoboundary M (p+q) s) (ht : IsModCoboundary M (p+q) t) :
        IsModCoboundary M (p+q) (M.add s t) := by
      refine ⟨M.add_homog _ _ _ hs.1 ht.1, ?_⟩
      rcases hs.2 with ⟨_,rfl⟩ | ⟨k,h,i,hi,rfl⟩
      · rw [M.zero_add]
        exact ht.2
      rcases ht.2 with ⟨_,rfl⟩ | ⟨j,g,o,ho,rfl⟩
      · rw [M.add_zero]
        exact hs.2
      have : k = j := by omega
      subst j
      exact .inr ⟨k,h,_,M.add_homog _ _ _ hi ho,M.d_add _ _⟩
    have w := plus _ _ u v
    rw [M.add_smul, (r x).2, M.smul_add, (l b).2, M.add_assoc,
      ← M.add_assoc (M.neg (M.smul b x)), M.neg_add_cancel, M.zero_add] at w
    exact w
  · intro S e h
    refine ⟨⟨fun u => ?_, square S e⟩, fun he => ⟨_,spec S e h he⟩⟩
    have v := congrArg Prod.fst (u (S.zero,S.one))
    simpa only [twistedS1Diff, dz, dn, S.eps_one, S.one_mul, S.zero_add,
      S.eps_zero, (zm S e).1, S.add_zero] using v
  · intro S a b ha hb
    constructor
    · rintro ⟨c,hc,h⟩
      have u := congrArg Prod.fst (h (S.zero,S.one))
      simp only [twistedS1Diff, gaugeMap, dz, dn, S.eps_one, S.one_mul, S.zero_add,
        (zm S c).1, S.add_zero] at u
      refine ⟨ha,hb,S.add_homog _ _ _ ha.1 (S.neg_homog _ _ hb.1), .inr ⟨1,rfl,c,hc,?_⟩⟩
      rw [← u, swap, S.add_assoc, S.neg_add_cancel, S.add_zero]
    · rintro ⟨_,_,_,h⟩
      rcases h with ⟨h,_⟩ | ⟨k,h,c,hc,dc⟩
      · omega
      have : k = 1 := by omega
      subst k
      refine ⟨c,hc,fun x => ?_⟩
      have t : S.add (S.d c) b = a := by
        rw [dc,S.add_assoc,S.neg_add_cancel,S.add_zero]
      simp only [twistedS1Diff, gaugeMap, S.d_add, S.leibniz]
      rw [S.add_assoc (S.d x.1), S.add_assoc (S.mul (S.d x.2) c),
        ← S.left_distrib, t, S.add_comm (S.mul (S.d x.2) c), ← S.add_assoc]
  · let S : CDGA := {
      carrier := ℤ
      zero := 0
      one := 1
      add := (· + ·)
      neg := Neg.neg
      mul := (· * ·)
      d := fun _ => 0
      eps := id
      IsHomog := fun n x => n % 2 = 0 ∨ x = 0
      add_assoc := add_assoc
      zero_add := zero_add
      add_zero := add_zero
      add_comm := add_comm
      neg_add_cancel := neg_add_cancel
      mul_assoc := mul_assoc
      one_mul := one_mul
      mul_one := mul_one
      left_distrib := mul_add
      right_distrib := add_mul
      eps_zero := rfl
      eps_one := rfl
      eps_add := fun _ _ => rfl
      eps_mul := fun _ _ => rfl
      eps_invol := fun _ => rfl
      d_add := fun _ _ => rfl
      d_sq := fun _ => rfl
      d_eps := fun _ => rfl
      leibniz := by intros; simp
      zero_homog := fun _ => .inr rfl
      one_homog := .inl rfl
      add_homog := by intros; omega
      neg_homog := by intros; omega
      mul_homog := by
        rintro p q a b (hp|rfl) (hq|rfl) <;> simp
        omega
      d_homog := fun _ _ _ => .inr rfl
      eps_homog_even := fun _ _ _ _ => rfl
      eps_homog_odd := by intros; unfold id; omega
      graded_comm := by
        rintro p q a b (hp|rfl) (hq|rfl)
        · rw [Nat.mul_mod, hp]
          simp [mul_comm]
        all_goals simp }
    have h : S.IsHomog 2 S.one := Or.inl rfl
    let M := bundle S S.zero (S.zero_homog 2) (dz S)
    let N := bundle S S.one h (dn S)
    have all (m : N.carrier) (hm : IsModCocycle N 2 m) : IsModCoboundary N 2 m := by
      change ℤ × ℤ at m
      have u : (0 : ℤ) + m.2 * 1 = 0 := congrArg Prod.fst hm.2
      simp at u
      refine ⟨hm.1, .inr ⟨1,rfl,((0,m.1) : ℤ × ℤ), ⟨Or.inr rfl,.inr ⟨0,rfl,Or.inl rfl⟩⟩, ?_⟩⟩
      change ((0 + m.1 * 1, 0) : ℤ × ℤ) = m
      exact Prod.ext (by simp) u.symm
    let m : M.carrier := ((1,0) : ℤ × ℤ)
    have c : IsModCocycle M 2 m :=
      ⟨⟨Or.inl rfl,.inr ⟨1,rfl,Or.inr rfl⟩⟩,rfl⟩
    have d : ¬ IsModCoboundary M 2 m := by
      rintro ⟨_,⟨u,_⟩ | ⟨k,_,v,_,dv⟩⟩
      · omega
      · change ℤ × ℤ at v
        have u : (0 : ℤ) + v.2 * 0 = 1 := congrArg Prod.fst dv
        simp at u
    exact ⟨S,S.one,M,N,⟨h,dn S⟩,spec S S.zero (S.zero_homog 2) (dz S),spec S S.one h (dn S),all,⟨m,c,d⟩,
      fun f => ⟨m,c,d,all _ (cyc S M N f 2 m c)⟩⟩
