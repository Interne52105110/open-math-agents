import OMAStatements.S_mo_368758
import Mathlib

/-!
Reindex the products by shifts. Package homogeneous elements with
their degrees so that associativity becomes ordinary equality.
The two inverse identities force the unit to equal its negative.
-/

open OMA.S_mo_368758 in
theorem OMA.solution : type_of% @OMA.S_mo_368758.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro α E
    have eq (x y : α) : E.op1 x y = E.op2 x y := by
      simpa only [E.op2_right_id,E.op2_left_id,E.op1_right_id,E.op1_left_id]
        using E.interchange x E.e E.e y
    refine ⟨eq,?_,?_⟩
    · intro x y
      rw [eq y x]
      simpa only [E.op2_right_id,E.op2_left_id,E.op1_right_id,E.op1_left_id]
        using E.interchange E.e x y E.e
    · intro x y z
      have h := E.interchange x y E.e z
      rw [E.op2_left_id,E.op1_right_id,← eq,← eq] at h
      exact h
  · intro C Y
    let e : Bijection ℤ ℤ := ⟨fun n => n-1,fun n => n+1,by intro; omega,by intro; omega⟩
    refine ⟨C.equiv_trans (C.loop_prod _ _) (C.equiv_trans (C.prod_map ?_)
      (C.prod_reindex e Y.space))⟩
    intro i
    simpa [e] using Y.bond (i-1)
  · intro C d Y
    have hd := Y.hd
    let e : Bijection (Fin d) (Fin d) :=
      ⟨fun i => ⟨if i.val+1 < d then i.val+1 else 0,by split <;> omega⟩,
       fun i => ⟨if i.val = 0 then d-1 else i.val-1,by split <;> omega⟩,
       by
         intro i
         have hi := i.isLt
         apply Fin.ext
         change (if (if i.val+1 < d then i.val+1 else 0) = 0 then d-1
           else (if i.val+1 < d then i.val+1 else 0)-1) = i.val
         by_cases h : i.val+1 < d
         · rw [if_pos h,if_neg (by omega)]
           omega
         · rw [if_neg h,if_pos rfl]
           omega,
       by intro i; have hi := i.isLt; apply Fin.ext; dsimp only; split_ifs <;> omega⟩
    refine ⟨C.equiv_trans (C.loop_prod _ _) (C.equiv_trans (C.prod_map ?_)
      (C.prod_reindex e (fun i => iterLoop C i.val Y.base)))⟩
    intro i
    change C.Equiv (iterLoop C (i.val+1) Y.base) (iterLoop C (if i.val+1 < d then i.val+1 else 0) Y.base)
    split
    · exact C.equiv_refl _
    · rw [show i.val+1 = d by omega]
      exact Y.period
  · intro A
    have neg : A.one = A.neg A.one := by
      have h : A.mul A.u A.uInv = A.neg (A.mul A.uInv A.u) := A.mul_comm A.u A.uInv
      rwa [A.u_mul_uInv,A.uInv_mul_u] at h
    have dbl : A.add A.one A.one = A.zero 0 := by
      exact (congrArg (fun x => A.add x A.one) neg).trans (A.add_left_neg _)
    have mc {k} (x : A.R k) (r : A.R 0) :
        cast (congrArg A.R (Int.zero_add k)) (A.mul r x) =
          cast (congrArg A.R (Int.add_zero k)) (A.mul x r) := by
      have h : cast (congrArg A.R (Int.add_comm 0 k)) (A.mul r x) = A.mul x r := by
        simpa [koszulOdd] using A.mul_comm r x
      rw [← h,cast_cast]
    have ca {i j : ℤ} (h : i = j) (x y : A.R i) :
        cast (congrArg A.R h) (A.add x y) =
        A.add (cast (congrArg A.R h) x) (cast (congrArg A.R h) y) := by subst j; rfl
    have ad (k : ℤ) (x : A.R k) (r s : A.R 0) :
        cast (congrArg A.R (Int.zero_add k)) (A.mul (A.add r s) x) =
        A.add (cast (congrArg A.R (Int.zero_add k)) (A.mul r x))
          (cast (congrArg A.R (Int.zero_add k)) (A.mul s x)) := by
      rw [mc,mc,mc,A.left_distrib,ca (Int.add_zero k)]
    have zz {k} (x : A.R k) (h : A.add x x = x) : x = A.zero k := by
      have t := congrArg (fun y => A.add (A.neg x) y) h
      rwa [← A.add_assoc,A.add_left_neg,A.zero_add] at t
    refine ⟨?_,?_,fun k => ad k (unitPow A k),?_⟩
    · intro k x
      have h := ad k x A.one A.one
      rw [dbl,A.one_mul] at h
      rw [← h]
      apply zz
      rw [← ad,A.zero_add]
    all_goals
      let M := Sigma A.R
      let j : {k : ℤ} → A.R k → M := fun {k} x => ⟨k,x⟩
      have jc {a b : ℤ} (h : a = b) (x : A.R a) :
          j (cast (congrArg A.R h) x) = j x := by subst b; rfl
      have ji {a} : Function.Injective (@j a) := by
        intro x y h
        exact eq_of_heq (Sigma.mk.inj h).2
      let op : M → M → M := fun x y => j (A.mul x.2 y.2)
      have assoc (x y z : M) : op (op x y) z = op x (op y z) :=
        (jc (Int.add_assoc x.1 y.1 z.1) _).symm.trans (congrArg j (A.mul_assoc x.2 y.2 z.2))
      have left (x : M) : op (j A.one) x = x :=
        (jc (Int.zero_add x.1) _).symm.trans (congrArg j (A.one_mul x.2))
      have comm (x : M) (r : A.R 0) : op (j r) x = op x (j r) :=
        (jc (Int.zero_add x.1) _).symm.trans ((congrArg j (mc x.2 r)).trans (jc (Int.add_zero x.1) _))
      have right (x : M) : op x (j A.one) = x := (comm x _).symm.trans (left x)
      let P := fun k => j (unitPow A k)
      have succ (n : ℤ) : P (n+1) = op (P n) (j A.u) := by
        cases n with
        | ofNat n => rfl
        | negSucc n =>
          have hn : P (.negSucc n) = op (P (Int.negSucc n + 1)) (j A.uInv) := by
            unfold P
            rw [unitPow,jc (show -((n+1 : ℕ) : ℤ) = Int.negSucc n by omega),unitPowNeg,
              jc (show -(n : ℤ) + (-1) = -((n+1 : ℕ) : ℤ) by omega)]
            cases n with
            | zero => rfl
            | succ n => rfl
          rw [hn,assoc,show op (j A.uInv) (j A.u) = j A.one from congrArg j A.uInv_mul_u,right]
      have pp (p q : ℤ) : P (p+q) = op (P p) (P q) := by
        induction q using Int.induction_on with
        | zero => rw [add_zero]; exact (right (P p)).symm
        | succ n ih => rw [← add_assoc,succ,succ (n : ℤ),ih,assoc]
        | pred n ih =>
          have can (x y : M) (h : op x (j A.u) = op y (j A.u)) : x = y := by
            have t := congrArg (fun z => op z (j A.uInv)) h
            rwa [assoc,assoc,show op (j A.u) (j A.uInv) = j A.one from congrArg j A.u_mul_uInv,right,right] at t
          apply can
          rw [assoc,← succ,← succ,show p + (-↑n - 1) + 1 = p + -↑n by omega,
            show -(n : ℤ) - 1 + 1 = -↑n by omega,ih]
      have lm (k) (r : A.R 0) : j (laurentMap A k r) = op (j r) (P k) := jc (Int.zero_add k) (A.mul r (unitPow A k))
    · intro k
      let inv := fun x : A.R k => cast (congrArg A.R (add_neg_cancel k)) (A.mul x (unitPow A (-k)))
      have iv (x : A.R k) : j (inv x) = op (j x) (P (-k)) := jc (add_neg_cancel k) (A.mul x (unitPow A (-k)))
      refine ⟨inv,?_,?_⟩
      · intro r
        apply ji
        rw [iv,lm,assoc,← pp,add_neg_cancel]
        exact right _
      · intro x
        apply ji
        rw [lm,iv,assoc,← pp,neg_add_cancel]
        exact right _
    · intro p q r s
      apply ji
      change j (laurentMap A (p+q) (A.mul r s)) = op (j (laurentMap A p r)) (j (laurentMap A q s))
      rw [lm,lm,lm,pp]
      change op (op (j r) (j s)) _ = _
      rw [assoc,assoc (j r) (P p),← assoc (j s),comm (P p),assoc]
  · have cc {a b : ℤ} (h : a = b) (x : Bool) :
        cast (congrArg (fun _ : ℤ => Bool) h) x = x := by subst b; rfl
    refine ⟨{ R := fun _ => Bool
              zero := fun _ => false
              one := true
              add := xor
              neg := id
              mul := Bool.and
              add_assoc := by intro k; decide
              zero_add := by intro k; decide
              add_comm := by intro k; decide
              add_left_neg := by intro k; decide
              one_mul := by intro q a; rw [cc (Int.zero_add 0)]; cases a <;> rfl
              mul_assoc := by intro p q r a b c; rw [cc (Int.zero_add 0)]; exact Bool.and_assoc _ _ _
              mul_comm := by intro p q a b; rw [cc (Int.zero_add 0)]; split <;> exact Bool.and_comm _ _
              left_distrib := by intro p q; decide
              u := true
              uInv := true
              u_mul_uInv := rfl
              uInv_mul_u := rfl }, ?_⟩
    exact (by decide : true ≠ false)
