import OMAStatements.S_mo_420131
import Mathlib

/-!
Use representatives for the orbit fibers and rotate the polygon by multiples
of its quotient size. The row sum counts both neighbors with multiplicity.
A section forces the multiplicity to divide the valuation of the parameter.
-/

open scoped Fin.CommRing in
open OMA.S_mo_420131 in
theorem OMA.solution : type_of% @OMA.S_mo_420131.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ _ h2
    have tau (x : EPoint K) : tauP (tauP x) = x := by
      have h := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r x (tauP x))
      rcases h with e|e
      · exact (congrArg tauP e).trans e
      · exact e.symm
    have nt (x : K) (h : x ≠ 0) : x ≠ -x := by
      intro e
      exact mul_ne_zero h2 h (by linear_combination e)
    have smooth (a x y : K) (ha : a ≠ 0) (h : y^2 = x^3 + a*x) :
        3*x^2+a ≠ 0 ∨ -(2*y) ≠ 0 := by
      by_contra! e
      have ey := (mul_eq_zero.mp (neg_eq_zero.mp e.2)).resolve_left h2
      subst y
      have hx : 2*a*x = 0 := by linear_combination -3*h - x*e.1
      have := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero h2 ha)
      subst x
      exact ha (by simpa using e.1)
    refine ⟨?_,?_,?_,?_,⟨?_,?_⟩,?_⟩
    · intro x y h
      simpa [sub_eq_add_neg] using smooth (-1) x y (by simp) (by simpa [sub_eq_add_neg] using h)
    · exact fun x y => smooth 4 x y (by rw [show (4 : K) = 2*2 by ring]; exact mul_ne_zero h2 h2)
    · rintro ⟨x,t⟩
      refine ⟨by simp [involution,tau],fun h => ?_⟩
      have e : tauP x = x := congrArg Prod.fst h
      cases x with
      | infty => simp [tauP] at e
      | affine x y he =>
        by_cases hx : x = 0
        · simp [tauP,hx] at e
        simp [tauP,hx] at e
        have a : x^2 = -1 := by
          have b : -x⁻¹*x = x*x := congrArg (· * x) e.1
          rw [neg_mul,inv_mul_cancel₀ hx] at b
          exact (sq x).trans b.symm
        have b : -y = y := by simpa [inv_pow,a] using e.2
        have hy : y = 0 := by by_contra hn; exact nt y hn b.symm
        rw [hy, pow_succ x 2, a] at he
        exact mul_ne_zero h2 hx (by linear_combination he)
    · intro t ht
      constructor
      · intro x y h
        have e : (surfOrbSetoid K).r (x,t) (y,t) :=
          Quotient.exact (congrArg Subtype.val h)
        rcases e with e|e
        · exact congrArg Prod.fst e
        exact (nt t ht (congrArg Prod.snd e)).elim
      · rintro ⟨s,h⟩
        induction s using Quotient.inductionOn with
        | _ p =>
          obtain ⟨x,u⟩ := p
          change u^2 = t^2 at h
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
          · exact ⟨x,rfl⟩
          · refine ⟨tauP x,Subtype.ext ?_⟩
            apply Quotient.sound
            exact Or.inr (by simp [involution,tau])
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          intro h
          have e : (surfOrbSetoid K).r (x,0) (y,0) :=
            Quotient.exact (congrArg Subtype.val h)
          apply Quotient.sound
          rcases e with e|e
          · exact Or.inl (congrArg Prod.fst e)
          · exact Or.inr (congrArg Prod.fst e)
    · rintro ⟨s,h⟩
      induction s using Quotient.inductionOn with
      | _ p =>
        obtain ⟨x,t⟩ := p
        change t^2 = 0 at h
        have : t = 0 := by by_contra ht; exact pow_ne_zero _ ht h
        subst t
        exact ⟨Quotient.mk _ x,rfl⟩
    · intro x y t hx h
      dsimp only
      rw [inv_neg,inv_inv,mul_pow y _ 2, h]
      constructor
      · ring
      refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
  · intro K _ m hm E A z hz hm0
    refine ⟨fun k p h => A.act_free k p.1 (congrArg Prod.fst h),?_,?_,?_⟩
    · intro t ht
      constructor
      · intro x y h
        have e : (prodCyclicSetoid hm0 A z hz.1).r (x,t) (y,t) :=
          Quotient.exact (congrArg Subtype.val h)
        obtain ⟨k,hk,e⟩ := e
        have he : t = z^k*t := congrArg Prod.snd e
        have h1 : z^k = 1 := mul_right_cancel₀ ht (by rw [one_mul]; exact he.symm)
        have hk0 : k = 0 := by by_contra hn; exact hz.2.1 k (by omega) hk h1
        subst k
        exact (A.act_zero x).symm.trans (congrArg Prod.fst e).symm
      · rintro ⟨s,h⟩
        induction s using Quotient.inductionOn with
        | _ p =>
          obtain ⟨x,u⟩ := p
          change u^m = t^m at h
          have hu : u ≠ 0 := fun e => pow_ne_zero m ht (h.symm.trans (by rw [e,zero_pow hm0.ne']))
          obtain ⟨k,hk,e⟩ := hz.2.2 (t/u) (by rw [div_pow,h,div_self (pow_ne_zero m ht)])
          refine ⟨A.act k x,Subtype.ext (Eq.symm ?_)⟩
          apply Quotient.sound
          exact ⟨k,hk,Prod.ext rfl ((div_eq_iff hu).mp e)⟩
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          intro h
          have e : (prodCyclicSetoid hm0 A z hz.1).r (x,0) (y,0) :=
            Quotient.exact (congrArg Subtype.val h)
          obtain ⟨k,hk,e⟩ := e
          exact Quotient.sound ⟨k,hk,congrArg Prod.fst e⟩
    · rintro ⟨s,h⟩
      induction s using Quotient.inductionOn with
      | _ p =>
        obtain ⟨x,t⟩ := p
        change t^m = 0 at h
        have : t = 0 := by by_contra ht; exact pow_ne_zero _ ht h
        subst t
        exact ⟨Quotient.mk _ x,rfl⟩
  · intro m v hm hv
    have mv : 0 < m*v := Nat.mul_pos (by omega) hv
    let _ : NeZero (m*v) := ⟨mv.ne'⟩
    let _ : NeZero v := ⟨by omega⟩
    have cast (n : ℕ) : (n : Fin (m*v)) = 0 ↔ m*v ∣ n := by
      rw [Fin.ext_iff, Fin.val_natCast, Fin.val_zero,Nat.dvd_iff_mod_eq_zero]
    let A : FreeCyclicAction m (Fin (m*v)) :=
      { act := fun k i => i + ↑(k*v)
        act_zero := by simp
        act_add := by intros; simp only [add_mul,Nat.cast_add]; abel
        act_period := by intro x; rw [(cast _).mpr (dvd_refl _), add_zero]
        act_free := by
          intro k x h
          have e : (↑(k*v) : Fin (m*v)) = 0 := add_left_cancel (h.trans (add_zero x).symm)
          exact (Nat.mul_dvd_mul_iff_right hv).mp ((cast _).mp e) }
    have adj (n : ℕ) [NeZero n] (i j : Fin n) :
        (i.val+1)%n = j.val ↔ i+1 = j := by
      rw [← Nat.cast_one (R := Fin n), Fin.ext_iff, Fin.val_add, Fin.val_natCast,
        Nat.add_mod_mod]
    have row (i : Fin v) : finSum v (kodairaInter v i) = 0 := by
      have fs (n) (f : Fin n → ℤ) : finSum n f = ∑ j, f j := by
        induction n with
        | zero => simp [finSum]
        | succ n ih => rw [finSum,ih,Fin.sum_univ_castSucc]; rfl
      rw [fs]
      have eq (j : Fin v) : kodairaInter v i j =
          (if j = i+1 then 1 else 0) + (if j = i-1 then 1 else 0) -
          (if j = i then 2 else 0) := by
        by_cases h : v = 1
        · have e : ∀ a b : Fin v, a = b := fun a b => Fin.ext (by omega)
          rw [kodairaInter,if_pos h,if_pos (e j (i+1)),if_pos (e j (i-1)),if_pos (e j i)]
          decide
        have one : (1 : Fin v) ≠ 0 := by
          rw [← Nat.cast_one (R := Fin v), Ne, Fin.ext_iff, Fin.val_natCast, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)]
          decide
        have a : i+1 ≠ i := fun e => one (add_left_cancel (e.trans (add_zero i).symm))
        have b : i-1 ≠ i := by intro e; exact a ((eq_sub_iff_add_eq.mp e.symm))
        by_cases t : v = 2
        · have two (x : Fin v) (hx : x ≠ i) : j = i ∨ j = x := by
            rw [Fin.ext_iff, Fin.ext_iff]
            have := Fin.ext_iff.not.mp hx
            omega
          have c := two _ a
          have d := two _ b
          simp only [kodairaInter,if_neg h,if_pos t]
          split_ifs <;> grind
        have c : i+1 ≠ i-1 := by
          intro e
          have g := eq_sub_iff_add_eq.mp e
          rw [add_assoc] at g
          have z : ((1+1 : ℕ) : Fin v) = 0 := by
            rw [Nat.cast_add,Nat.cast_one]
            exact add_left_cancel (g.trans (add_zero i).symm)
          rw [Fin.ext_iff,Fin.val_natCast,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at z
          contradiction
        simp only [kodairaInter,if_neg h,if_neg t,neronAdj,adj,← eq_sub_iff_add_eq]
        split_ifs <;> grind
      simp_rw [eq]
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      simp
    refine ⟨⟨A,?_,?_,?_⟩,?_,?_⟩
    · intro k i
      change (i + (↑(k*v) : Fin (m*v))).val % v = _
      rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_mod_of_dvd _ (dvd_mul_left v m),
        Nat.add_mul_mod_self_right]
    · intro k i j h
      simp only [neronAdj,adj] at h ⊢
      dsimp only [A]
      rcases h with h|h
      · left; rw [← h]; abel
      · right; rw [← h]; abel
    · intro i j h
      have e : j.val + (i.val/v)*v = i.val + (j.val/v)*v := by
        have a := Nat.mod_add_div i.val v
        have b := Nat.mod_add_div j.val v
        rw [mul_comm (i.val/v),mul_comm (j.val/v)]
        omega
      let k := j.val/v + m - i.val/v
      have ik : i.val/v < m := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
      have ek : j.val + m*v = i.val + k*v := by
        have t : k + i.val/v = j.val/v + m := Nat.sub_add_cancel (ik.le.trans (Nat.le_add_left _ _))
        have u := congrArg (· * v) t
        simp only [add_mul] at u
        omega
      refine ⟨k%m,Nat.mod_lt _ (by omega),?_⟩
      change j = i + ↑(k%m*v)
      have u := congrArg (fun n : ℕ => (n : Fin (m*v))) ek
      simp only [Nat.cast_add,Fin.cast_val_eq_self,(cast (m*v)).mpr (dvd_refl _),add_zero] at u
      rw [u]
      congr 1
      have w := congrArg (fun n : ℕ => (↑(n*v) : Fin (m*v))) (Nat.mod_add_div k m)
      rw [add_mul,show m*(k/m)*v = m*v*(k/m) by ring,Nat.cast_add,
        Nat.cast_mul (m*v), (cast _).mpr (dvd_refl _),zero_mul,add_zero] at w
      exact w.symm
    · intro i
      refine ⟨by rw [row,mul_zero],?_⟩
      unfold kodairaInter
      split_ifs <;> norm_num
    · simp_rw [row]
      have z (n) : finSum n (fun _ => 0) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [finSum,ih,add_zero]
      rw [z,mul_zero]
  · intro B R _ _ V p s h m w e eq
    let _ : Nontrivial B := ⟨⟨V.u,0,V.u_ne_zero⟩⟩
    have u := congrArg s eq
    rw [h,map_mul,map_pow] at u
    have hn : s w ^ m * s (e : R) ≠ 0 := u ▸ V.u_ne_zero
    have a := left_ne_zero_of_mul hn
    have b := right_ne_zero_of_mul hn
    have hu := e.isUnit.map s
    have hz : V.ord (s (e : R)) = 0 := by
      obtain ⟨y,hy⟩ := hu.exists_right_inv
      have h1 := V.ord_mul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h1
      have h2 := V.ord_mul _ _ b (right_ne_zero_of_mul (show s (e : R) * y ≠ 0 by rw [hy]; exact one_ne_zero))
      rw [hy] at h2
      omega
    have pw (n : ℕ) (hn : s w ^ n ≠ 0) : V.ord (s w ^ n) = n * V.ord (s w) := by
      induction n with
      | zero =>
        have h1 := V.ord_mul 1 1 one_ne_zero one_ne_zero
        rw [one_mul] at h1
        simp only [pow_zero,zero_mul]
        omega
      | succ n ih =>
        rw [pow_succ] at hn ⊢
        rw [V.ord_mul _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
          ih (left_ne_zero_of_mul hn),Nat.succ_mul]
    have t := V.ord_u
    rw [u,V.ord_mul _ _ a b,hz,add_zero,pw m a] at t
    exact Nat.eq_one_of_dvd_one ⟨_,t.symm⟩
