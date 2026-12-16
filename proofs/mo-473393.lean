import OMAStatements.S_mo_473393
import Mathlib

/-!
Use inhabited contexts and constant types. Recursion reads the natural number
at the chosen point. Identity types are constant Boolean automorphism types.
Pair each program with two sentences and certify opposite outputs by time.
-/

open OMA.S_mo_473393 in
theorem OMA.solution : type_of% @OMA.S_mo_473393.main := by
  classical
  let B := Unit → Bool
  let P := Bijection B B
  let p : P := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  let q : P := ⟨fun f i => !(f i), fun f i => !(f i),
    fun f => funext fun i => Bool.not_not (f i),
    fun f => funext fun i => Bool.not_not (f i)⟩
  have hp : p ≠ q := by
    intro h
    have e := congrArg (fun r : P => r.toFun (fun _ => false) ()) h
    exact Bool.false_ne_true e
  have fin : Finite P := by
    apply Finite.of_injective (fun r : P => (r.toFun, r.invFun))
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  let _ : Fintype P := Fintype.ofFinite P
  let M : ComputableHoTTModel := {
    Con := Σ X : Type, X
    Sub := fun X Y => X.1 → Y.1
    idSub := fun _ => id
    compSub := fun f g x => g (f x)
    id_compSub := fun _ => rfl
    compSub_id := fun _ => rfl
    compSub_assoc := fun _ _ _ => rfl
    emptyCon := ⟨Unit, ()⟩
    toEmpty := fun _ _ => ()
    toEmpty_uniq := fun _ => rfl
    Ty := fun _ => Σ A : Type, A
    Tm := fun X A => X.1 → A.1
    subTy := fun A _ => A
    subTm := fun t f x => t (f x)
    subTy_id := fun _ => rfl
    subTy_comp := fun _ _ _ => rfl
    subTm_id := fun _ => HEq.rfl
    subTm_comp := fun _ _ _ => HEq.rfl
    ext := fun X A => ⟨X.1 × A.1, X.2, A.2⟩
    proj := fun _ => Prod.fst
    var := fun _ => Prod.snd
    pairSub := fun f t x => (f x, t x)
    proj_pairSub := fun _ _ => rfl
    var_pairSub := fun _ _ => HEq.rfl
    pairSub_eta := fun _ => rfl
    pairSub_comp := fun _ _ _ => rfl
    Pi := fun A C => ⟨A.1 → C.1, fun _ => C.2⟩
    lam := fun t x a => t (x,a)
    unlam := fun f x => f x.1 x.2
    Pi_beta := fun _ => rfl
    Pi_eta := fun _ => rfl
    Sigma := fun A C => ⟨A.1 × C.1, A.2, C.2⟩
    mkPair := fun a b x => (a x,b x)
    fst := fun t x => (t x).1
    snd := fun t x => (t x).2
    Sigma_beta1 := fun _ _ => rfl
    Sigma_beta2 := fun _ _ => HEq.rfl
    Sigma_eta := fun _ => rfl
    IdTy := fun _ _ _ => ⟨P,p⟩
    reflTm := fun _ _ => p
    J_elim := fun _ _ _ _ _ d _ _ _ _ _ => d
    J_beta := fun _ _ _ _ _ _ => rfl
    NatTy := fun _ => ⟨Nat,0⟩
    zeroTm := fun _ _ => 0
    succTm := fun t x => Nat.succ (t x)
    natRec := fun {X} _ z s n => Nat.rec z (fun _ a => s a) (n X.2)
    natRec_zero := fun _ _ _ => rfl
    natRec_succ := fun _ _ _ _ => rfl
    BoolTy := fun _ => ⟨Bool,false⟩
    trueTm := fun _ _ => true
    falseTm := fun _ _ => false
    true_ne_false := fun h => Bool.noConfusion (congrFun h ())
    UTy := fun _ => ⟨Unit,()⟩
    ElTy := fun _ => ⟨Bool,false⟩
    codeBool := fun _ _ => ()
    El_codeBool := p
    univalence := fun _ _ => ⟨fun f => f (), fun r _ => r, fun _ => rfl, fun _ => rfl⟩
    not_uip := ⟨fun _ => p, fun _ => q, fun h => hp (congrFun h ())⟩
    decNat := Classical.decEq _
    decBool := Classical.decEq _
    decU := Classical.decEq _
    decIdU := fun _ _ => Classical.decEq _
    encU := fun _ => 0
    encU_inj := fun _ _ _ => Subsingleton.elim _ _
    encIdU := fun t => (Fintype.equivFin P (t ())).val
    encIdU_inj := fun _ _ h => funext fun _ => (Fintype.equivFin P).injective (Fin.ext h)
  }
  have uniq (E : StepEval) (e x : Nat) :
      E.HaltsWith e x true → E.HaltsWith e x false → False := by
    rintro ⟨t,ht⟩ ⟨u,hu⟩
    have a := E.mono e x t (max t u) true (le_max_left _ _) ht
    have b := E.mono e x u (max t u) false (le_max_right _ _) hu
    exact Bool.noConfusion (Option.some.inj (a.symm.trans b))
  have no (E : StepEval) (T : RosserSystem E) (e : Nat) :
      ¬ DecidesIn E e T.Provable (fun x => T.Provable (T.neg x)) := by
    rintro ⟨tot,pos,neg⟩
    obtain ⟨x,a,b⟩ := T.rosser_diag e
    obtain ⟨v,hv⟩ := tot x
    cases v with
    | false => exact uniq E e x (pos x (b hv)) hv
    | true => exact uniq E e x hv (neg x (a hv))
  refine ⟨⟨M⟩, no, ?_⟩
  intro E
  let flip := fun x : Nat => if x % 2 = 0 then x + 1 else x - 1
  let check := fun t x : Nat =>
    decide (E.eval (x / 2) (2 * (x / 2)) t = some (decide (x % 2 = 1)))
  let T : RosserSystem E := {
    proofCheck := check
    neg := flip
    consistent := by
      rintro x ⟨⟨t,ht⟩,⟨u,hu⟩⟩
      have hf : flip x / 2 = x / 2 := by unfold flip; split <;> omega
      replace ht := of_decide_eq_true ht
      replace hu := of_decide_eq_true hu
      rw [hf] at hu
      by_cases h : x % 2 = 1
      · have g : flip x % 2 ≠ 1 := by unfold flip; split <;> omega
        rw [decide_eq_true h] at ht
        rw [decide_eq_false g] at hu
        exact uniq E _ _ ⟨t,ht⟩ ⟨u,hu⟩
      · have g : flip x % 2 = 1 := by unfold flip; split <;> omega
        rw [decide_eq_false h] at ht
        rw [decide_eq_true g] at hu
        exact uniq E _ _ ⟨u,hu⟩ ⟨t,ht⟩
    rosser_diag := by
      intro e
      refine ⟨2*e, ?_, ?_⟩
      · rintro ⟨t,h⟩
        refine ⟨t, decide_eq_true ?_⟩
        rw [show flip (2*e) / 2 = e by unfold flip; split <;> omega,
          decide_eq_true (show flip (2*e) % 2 = 1 by unfold flip; split <;> omega)]
        exact h
      · rintro ⟨t,h⟩
        refine ⟨t, decide_eq_true ?_⟩
        rw [show 2*e / 2 = e by omega, decide_eq_false (show 2*e % 2 ≠ 1 by omega)]
        exact h
  }
  have num (n : Nat) : M.numeral n () = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  refine ⟨M, fun f => T.Provable (f ()), T, ?_, ?_, no E T⟩
  · intro x
    change ¬ (T.Provable (M.numeral x ()) ∧ T.Provable (M.numeral (T.neg x) ()))
    rw [num, num]
    exact T.consistent x
  · intro x hx
    rw [num]
    exact hx
