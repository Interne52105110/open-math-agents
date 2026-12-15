import OMAStatements.S_mo_232814
import Mathlib

/-!
Subtract the constant term of an invariant and divide by the Artin–Schreier
polynomial. The remainder vanishes at all prime field elements, so induction
applies to the quotient. Use coefficient extraction for uniqueness and
the binomial expansion for homogeneous substitutions.
-/

open Polynomial in
open OMA.S_mo_232814 in
theorem OMA.solution : type_of% @OMA.S_mo_232814.main := by
  have shift (K : Type) [Field K] (a b : K) (f : K[X]) :
      unipShift a (unipShift b f) = unipShift (a + b) f := by
    simp [unipShift,comp_assoc,add_comp,add_assoc]
  have deg (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] :
      (artinSchreier K p).natDegree = p := by
    unfold artinSchreier
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact hp.out.one_lt
  have nc (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] (c : K) :
      artinSchreier K p ≠ C c := by
    intro e
    have d := deg p K
    rw [e,natDegree_C] at d
    exact hp.out.ne_zero d.symm
  have inj (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (f g : K[X])
      (e : f.comp (artinSchreier K p) = g.comp (artinSchreier K p)) : f = g := by
    apply sub_eq_zero.mp
    have h : (f-g).comp (artinSchreier K p) = 0 := by rw [sub_comp,e,sub_self]
    exact (comp_eq_zero_iff.mp h).resolve_right (fun k => nc p K _ k.2)
  have fixed (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
      IsUnipInvariant p (artinSchreier K p) := by
    intro a
    unfold unipShift artinSchreier
    rw [sub_comp,pow_comp,X_comp,add_pow_char, ← map_pow]
    have h : (a.val : K)^p = (a.val : K) := by
      exact map_natCast (frobenius K p) a.val
    rw [h]
    ring
  have rep (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (k : ℕ) (f : K[X]) :
      (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
      ∃! g : K[X], g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p) := by
    let T := artinSchreier K p
    have dt : T.natDegree = p := deg p K
    have mt : T.Monic := by
      apply monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast hp.out.one_lt
    have nt : T ≠ 1 := by simpa using nc p K 1
    have build (d : ℕ) (u : K[X]) (du : u.natDegree ≤ d) (hu : IsUnipInvariant p u) :
        ∃ g : K[X], u = g.comp T := by
      induction d using Nat.strong_induction_on generalizing u with
      | h d ih =>
        let c := u.eval 0
        have dv : T ∣ u - C c := by
          apply (modByMonic_eq_zero_iff_dvd mt).mp
          apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
            (show Function.Injective (ZMod.castHom (dvd_refl p) K) from ZMod.castHom_injective K)
          · intro a
            have he := congrArg (eval 0) (hu a)
            simp only [unipShift,eval_comp,eval_add,eval_X,eval_C,zero_add] at he
            have h : (a.val : K)^p = (a.val : K) := by
              exact map_natCast (frobenius K p) a.val
            rw [← ZMod.natCast_zmod_val a, map_natCast,modByMonic_eq_sub_mul_div]
            unfold T artinSchreier
            rw [eval_sub,eval_sub,eval_C,eval_mul,eval_sub,eval_pow,eval_X,h,sub_self,zero_mul,sub_zero,he]
            exact sub_self _
          · rw [ZMod.card, ← dt]
            exact natDegree_modByMonic_lt _ mt nt
        obtain ⟨q,hq⟩ := dv
        by_cases z : q = 0
        · rw [z,mul_zero,sub_eq_zero] at hq
          exact ⟨C c, by rw [C_comp,hq]⟩
        have dq : q.natDegree < d := by
          have hd := natDegree_sub_le u (C c)
          rw [hq,natDegree_mul mt.ne_zero z,dt,natDegree_C] at hd
          have := hp.out.pos
          omega
        have vq : IsUnipInvariant p q := by
          intro a
          apply mul_left_cancel₀ mt.ne_zero
          have e := congrArg (unipShift (a.val : K)) hq
          have ht : T.comp (X + C (a.val : K)) = T := fixed p K a
          have h : u.comp (X + C (a.val : K)) = u := hu a
          unfold unipShift at e ⊢
          rw [sub_comp,C_comp,mul_comp,h,ht,hq] at e
          exact e.symm
        obtain ⟨g,hg⟩ := ih _ dq q le_rfl vq
        exact ⟨X*g+C c, by rw [add_comp,mul_comp,X_comp,C_comp,← hg,← hq,sub_add_cancel]⟩
    constructor
    · rintro ⟨d,h⟩
      obtain ⟨g,e⟩ := build k f d h
      rw [e,natDegree_comp,dt] at d
      exact ⟨g,⟨(Nat.le_div_iff_mul_le hp.out.pos).mpr d,e⟩,
        fun y hy => inj p K y g (hy.2.symm.trans e)⟩
    · rintro ⟨g,⟨d,rfl⟩,_⟩
      constructor
      · rw [natDegree_comp,deg]
        exact (Nat.le_div_iff_mul_le hp.out.pos).mp d
      · intro a
        unfold unipShift
        rw [comp_assoc]
        exact congrArg g.comp (fixed p K a)
  refine ⟨?_,rep,?_,?_,?_,?_⟩
  · intro p hp K _ _
    refine ⟨fun f => by simp [unipShift],shift K,?_,?_⟩
    · intro a k f d
      rw [unipShift, ← taylor_apply,natDegree_taylor]
      exact d
    · intro f
      constructor
      · intro h
        have h1 := hp.out.one_lt
        simpa [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt h1] using h 1
      · intro h a
        suffices ∀ n : ℕ, unipShift (n : K) f = f from this _
        intro n
        induction n with
        | zero => simp [unipShift]
        | succ n ih => rw [Nat.cast_succ,← shift,h,ih]
  · intro p hp K _ _ k
    let T := artinSchreier K p
    have coeffD (n : ℕ) (c : Fin (n+1) → K) (j : Fin (n+1)) :
        (dehomog c).coeff j.val = c j := by
      simp [dehomog,Fin.val_inj]
    have expr (n : ℕ) (c : Fin (n+1) → K) :
        (dehomog c).comp T = ∑ j, C (c j) * T ^ j.val := by
      simp only [dehomog,sum_comp,mul_comp,C_comp,pow_comp,X_comp]
    have unique (n : ℕ) (g : K[X]) (d : g.natDegree ≤ n) :
        ∃! c : Fin (n+1) → K, g.comp T = ∑ j, C (c j) * T ^ j.val := by
      refine ⟨fun i => g.coeff i.val, ?_, ?_⟩
      · refine Eq.trans ?_ (expr n (fun i => g.coeff i.val))
        apply congrArg (fun u : K[X] => u.comp T)
        unfold dehomog
        rw [Fin.sum_univ_eq_sum_range (fun i => C (g.coeff i) * X^i)]
        exact g.as_sum_range_C_mul_X_pow' (by omega)
      · intro c e
        rw [← expr] at e
        have u := inj p K _ _ e
        funext j
        exact (coeffD n c j).symm.trans (congrArg (fun v : K[X] => v.coeff j.val) u.symm)
    refine ⟨?_,?_,?_,?_⟩
    · intro c e j
      rw [← expr] at e
      have u := inj p K (dehomog c) 0 (by rw [zero_comp]; exact e)
      rw [← coeffD _ c j,u,coeff_zero]
    · intro f d h
      obtain ⟨g,⟨dg,rfl⟩,_⟩ := (rep p K k f).mp ⟨d,h⟩
      exact unique _ g dg
    · intro lt f d h
      obtain ⟨g,⟨dg,rfl⟩,_⟩ := (rep p K k f).mp ⟨d,h⟩
      rw [Nat.div_eq_of_lt lt] at dg
      exact ⟨g.coeff 0, (congrArg (fun u : K[X] => u.comp T)
        (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dg))).trans C_comp⟩
    · intro lo hi
      refine ⟨⟨(deg p K).le.trans lo,fixed p K,nc p K⟩,?_⟩
      intro f d h
      obtain ⟨g,⟨dg,rfl⟩,_⟩ := (rep p K k f).mp ⟨d,h⟩
      have le : k/p < 2 := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr hi
      obtain ⟨c,hc,uc⟩ := unique 1 g (by omega)
      simp [Fin.sum_univ_two] at hc uc
      refine ⟨(c 0,c 1),hc,?_⟩
      rintro ⟨a,b⟩ e
      have h := uc ![a,b] e
      exact Prod.ext (congrFun h 0) (congrFun h 1)
  · intro k c a b d e
    let P (f : ℤ → ℤ → ℤ) := ∃ v : Fin (k+1) → ℤ, ∀ x y, evalHomog v x y = f x y
    have sums {I : Type} (s : Finset I) (f : I → ℤ → ℤ → ℤ)
        (h : ∀ i ∈ s, P (f i)) : P (fun x y => ∑ i ∈ s, f i x y) := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp [evalHomog]⟩
      | @insert i s hi ih =>
        obtain ⟨v,hv⟩ := h i (by simp)
        obtain ⟨w,hw⟩ := ih (fun j hj => h j (by simp [hj]))
        refine ⟨fun t => v t + w t,?_⟩
        intro x y
        dsimp only at hw ⊢
        rw [Finset.sum_insert hi,← hv,← hw]
        simp [evalHomog,add_mul,Finset.sum_add_distrib]
    refine sums Finset.univ (fun i x y => c i * (a*x+d*y)^(k-i.val) * (b*x+e*y)^i.val) ?_
    intro i _
    let term (u v : ℤ) (n r : ℕ) (x y : ℤ) := (u*x)^r * (v*y)^(n-r) * (n.choose r : ℤ)
    change P (fun x y => c i * (a*x+d*y)^(k-i.val) * (b*x+e*y)^i.val)
    rw [show (fun x y => c i * (a*x+d*y)^(k-i.val) * (b*x+e*y)^i.val) =
        (fun x y => ∑ j ∈ Finset.range (k-i.val+1), ∑ l ∈ Finset.range (i.val+1),
          c i * term a d (k-i.val) j x y * term b e i.val l x y) by
      funext x y
      rw [add_pow,Finset.mul_sum,Finset.sum_mul,add_pow (b*x) (e*y)]
      simp only [Finset.mul_sum,term]]
    refine sums (Finset.range (k-i.val+1)) (fun j x y => ∑ l ∈ Finset.range (i.val+1),
      c i * term a d (k-i.val) j x y * term b e i.val l x y) ?_
    intro j hj
    refine sums (Finset.range (i.val+1)) (fun l x y =>
      c i * term a d (k-i.val) j x y * term b e i.val l x y) ?_
    intro l hl
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    let t : Fin (k+1) := ⟨k-(j+l),by omega⟩
    let m := c i * (a^j * d^(k-i.val-j) * ((k-i.val).choose j : ℤ)) *
      (b^l * e^(i.val-l) * (i.val.choose l : ℤ))
    refine ⟨fun r => if r = t then m else 0,?_⟩
    intro x y
    simp only [evalHomog,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [show k-t.val = j+l by dsimp [t]; omega,
      show t.val = k-i.val-j+(i.val-l) by dsimp [t]; omega,pow_add,pow_add]
    simp only [m,term,mul_pow]
    ring
  · intro R _ k c m t
    simp [evalHomog,unipShift,dehomog,eval_finsetSum,add_comm t m]
  · intro p hp
    have h := hp.out.one_lt
    let T := artinSchreier (ZMod (p^2)) p
    have eq : (unipShift 1 T - T).coeff 1 = (p : ZMod (p^2)) := by
      simp [T,unipShift,artinSchreier,sub_comp,pow_comp,coeff_sub,coeff_add,
        coeff_X_add_one_pow,coeff_one,coeff_X_pow,show 1 ≠ p by omega]
    refine ⟨eq,?_⟩
    intro he
    change unipShift 1 T = T at he
    rw [he,sub_self,coeff_zero] at eq
    have dv := (CharP.cast_eq_zero_iff (ZMod (p^2)) (p^2) p).mp eq.symm
    have := Nat.le_of_dvd hp.out.pos dv
    nlinarith
