import OMAStatements.S_mo_219313
import Mathlib

/-!
Cyclicity forces the two factor orders to be coprime. For the dicyclic law
compute exponents modulo twice the parameter. Swapping the two factors
with the same exponent kills even rotations in every abelian image.
The quotient maps record exponent parity and the second coordinate.
-/

open OMA.S_mo_219313 in
theorem OMA.solution : type_of% @OMA.S_mo_219313.main := by
  have law (n : ℕ) (hn : 0 < n) (x y : Dic n) :
      (dicMul n hn x y).r.val % 2 =
        (x.r.val + y.r.val + if x.b && y.b then n else 0) % 2 := by
    rcases x with ⟨x,(_|_)⟩ <;> rcases y with ⟨y,(_|_)⟩ <;>
      simp only [dicMul, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true,
        Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|p) hp m A ⟨f,g,h,k,t⟩
    · omega
    let _ : Add (Fin m) := ⟨A.mul⟩
    let _ : Neg (Fin m) := ⟨A.inv⟩
    let _ : Zero (Fin m) := ⟨A.one⟩
    let _ : AddGroup (Fin m) := AddGroup.ofLeftAxioms A.mul_assoc A.one_mul A.mul_left_inv
    let e : ZMod (p+1) ≃+ Fin m × Fin m := { toFun := f, invFun := g, left_inv := h, right_inv := k, map_add' := t }
    have cyc : IsAddCyclic (Fin m × Fin m) := e.isAddCyclic.mp inferInstance
    have co := coprime_card_of_isAddCyclic_prod (Fin m) (Fin m)
    have eq := Fintype.card_congr (show Fin (p+1) ≃ Fin m × Fin m from ⟨f,g,h,k⟩)
    simp [Nat.card_eq_fintype_card,Nat.Coprime] at co
    simp at eq
    have hm : m = 1 := by omega
    subst m
    omega
  · intro n hn
    have nz : NeZero (2*n) := ⟨by omega⟩
    let a : Fin (2*n) := ⟨n,by omega⟩
    have aa : -a = a := by
      apply Fin.ext
      rw [Fin.val_neg']
      change (2*n-n) % (2*n) = n
      rw [show 2*n-n = n by omega,Nat.mod_eq_of_lt (by omega)]
    have f (x y : Fin (2*n)) (b : Bool) :
        dicMul n hn ⟨x,false⟩ ⟨y,b⟩ = ⟨x+y,b⟩ := rfl
    have t (x y : Fin (2*n)) (b : Bool) :
        dicMul n hn ⟨x,true⟩ ⟨y,b⟩ = ⟨x + -y + (if b then a else 0),!b⟩ := by
      cases b <;> simp only [dicMul, Dic.mk.injEq, Fin.ext_iff, Fin.val_add,
        Fin.val_neg', Nat.mod_add_mod, Nat.add_mod_mod, if_true, Bool.false_eq_true,
        if_false, Fin.val_zero, a, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x,(_|_)⟩ ⟨y,(_|_)⟩ ⟨z,(_|_)⟩ <;>
        simp [f,t,aa,add_assoc,add_comm,add_left_comm]
    · rintro ⟨x,b⟩
      change dicMul n hn ⟨0,false⟩ ⟨x,b⟩ = _
      rw [f,zero_add]
    · rintro ⟨x,(_|_)⟩
      · change dicMul n hn ⟨-x,false⟩ ⟨x,false⟩ = _
        rw [f, neg_add_cancel]
        rfl
      · change dicMul n hn ⟨x+a,true⟩ ⟨x,true⟩ = _
        have h : a + a = 0 := by nth_rw 1 [← aa]; exact neg_add_cancel _
        rw [t]
        change Dic.mk (x + a + -x + a) false = Dic.mk 0 false
        rw [add_right_comm x a (-x),add_neg_cancel,zero_add,h]
  · rintro n m _ _ ne ⟨f,g,h,k⟩
    let e (i : ℕ) : Dic i ≃ Fin (2*i) × Bool :=
      ⟨fun x => (x.r,x.b),fun x => ⟨x.1,x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have eq := Fintype.card_congr (((e n).symm.trans (show Dic n ≃ Dic m from ⟨f,g,h,k⟩)).trans (e m))
    simp at eq
    omega
  · refine ⟨⟨2,false⟩,⟨1,false⟩,⟨0,true⟩,⟨1,true⟩, ?_⟩
    refine ⟨(by intro h; cases h), rfl,rfl,rfl,rfl,?_⟩
    rintro ⟨x,b⟩
    fin_cases x <;> cases b <;> norm_num [dicOne,dicMul,Fin.ext_iff]
  · rintro n hn m G f hom ⟨x,b⟩ ⟨hb,hx⟩
    change b = false at hb
    subst b
    change x.val % 2 = 0 at hx
    let a : Fin (2*n) := ⟨x.val/2, by omega⟩
    let j : Dic n := ⟨⟨0,by omega⟩,true⟩
    have h1 : dicMul n hn ⟨a,false⟩ ⟨a,true⟩ = dicMul n hn ⟨x,false⟩ j := by
      simp only [dicMul,j,Dic.mk.injEq,Fin.ext_iff,a,add_zero,and_true]
      rw [show x.val/2+x.val/2=x.val by omega]
    have h2 : dicMul n hn ⟨a,true⟩ ⟨a,false⟩ = j := by
      simp only [dicMul,j,Dic.mk.injEq,Fin.ext_iff, Bool.false_eq_true, if_false,add_zero]
      rw [show a.val + (2*n-a.val) = 2*n by omega, Nat.mod_self]
      exact ⟨rfl,rfl⟩
    have eq : G.mul (f ⟨x,false⟩) (f j) = f j := by
      rw [← hom, ← h1, hom, G.mul_comm, ← hom, h2]
    have can := congrArg (fun y => G.mul (G.inv (f j)) y) eq
    rw [G.mul_comm (f ⟨x,false⟩), ← G.mul_assoc, G.mul_left_inv,G.one_mul] at can
    exact can
  · intro n hn he Z
    let φ : Dic n → Fin 2 × Fin 2 := fun x => (⟨x.r.val % 2,by omega⟩, if x.b then 1 else 0)
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro x y
      apply Prod.ext
      · apply Fin.ext
        change (dicMul n hn x y).r.val % 2 = (x.r.val % 2 + y.r.val % 2) % 2
        rw [law]
        split <;> omega
      · rcases x with ⟨x,(_|_)⟩ <;> rcases y with ⟨y,(_|_)⟩ <;>
          norm_num [φ,dicMul,Z,zmodGroup,Fin.ext_iff]
    · rintro ⟨a,b⟩
      refine ⟨⟨⟨a.val,by omega⟩,decide (b = 1)⟩, ?_⟩
      fin_cases a <;> fin_cases b <;> rfl
    · rintro ⟨a,(_|_)⟩ <;> simp [φ,Z,zmodGroup,inDicComm,Fin.ext_iff]
  · intro n hn ho Z
    let ψ := fun x : Dic n => (⟨(2*x.r.val + if x.b then 1 else 0) % 4,by omega⟩ : Fin 4)
    refine ⟨ψ, ?_, ?_, ?_⟩
    · intro x y
      have h := law n hn x y
      have b : (dicMul n hn x y).b = xor x.b y.b := by
        cases x with
        | mk r b => cases b <;> simp [dicMul]
      apply Fin.ext
      change (2*(dicMul n hn x y).r.val + if (dicMul n hn x y).b then 1 else 0) % 4 =
        ((ψ x).val + (ψ y).val) % 4
      rw [b]
      dsimp only [ψ]
      cases ex : x.b <;> cases ey : y.b <;> simp [ex,ey] at h ⊢ <;> omega
    · intro y
      refine ⟨⟨⟨y.val/2,by omega⟩,decide (y.val % 2 = 1)⟩, ?_⟩
      fin_cases y <;> rfl
    · rintro ⟨a,(_|_)⟩ <;> simp [ψ,Z,zmodGroup,inDicComm,Fin.ext_iff] <;> omega
