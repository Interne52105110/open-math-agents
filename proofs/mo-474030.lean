import OMAStatements.S_mo_474030
import Mathlib

/-!
Evaluate on the regular action and on representable local systems.
Negation gives a second linear symmetry. A one-object groupoid with
Boolean arrows detects the nonidentity two-cell.
-/

open OMA.S_mo_474030 in
theorem OMA.solution : type_of% @OMA.S_mo_474030.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro G
    have ext (a b : FiberAut G) (h : ∀ A x, a.app A x = b.app A x) : a = b := by
      have i : a.inv = b.inv := by
        funext A x
        exact ((congrArg (a.inv A) ((h A (b.inv A x)).trans (b.right_inv A x))).symm.trans
          (a.left_inv A (b.inv A x)))
      have e : a.app = b.app := funext fun A => funext (h A)
      cases a
      cases b
      simp only at e i
      cases e
      cases i
      rfl
    let R : GAction G := ⟨G.Carrier, G.mul, G.one_mul, G.mul_assoc⟩
    refine ⟨fun a => a.app R G.one, ext _ _ (fun A => A.act_one),
      fun g h => ext _ _ (fun A => A.act_mul g h), G.mul_one, ?_⟩
    intro a
    apply ext
    intro A x
    let f : GActionHom R A := ⟨fun g => A.act g x, fun g h => A.act_mul g h x⟩
    exact (a.nat f G.one).trans (congrArg (a.app A) (A.act_one x))
  · intro X
    have ext {x y : X.Obj} (a b : FiberNatIso X x y)
        (h : ∀ F t, a.app F t = b.app F t) : a = b := by
      have i : a.inv = b.inv := by
        funext F t
        exact ((congrArg (a.inv F) ((h F (b.inv F t)).trans (b.right_inv F t))).symm.trans
          (a.left_inv F (b.inv F t)))
      have e : a.app = b.app := funext fun F => funext (h F)
      cases a
      cases b
      simp only at e i
      cases e
      cases i
      rfl
    refine ⟨fun x => ext _ _ (fun F => F.map_id x),
      fun _ _ _ g f => ext _ _ (fun F => F.map_comp g f), ?_⟩
    intro x y
    let R : LocalSys X := ⟨X.Hom x, fun g f => X.comp g f, fun _ f => X.id_comp f,
      fun g f t => X.comp_assoc g f t⟩
    refine ⟨fun a => a.app R (X.id x), fun g => X.comp_id g, ?_⟩
    intro a
    apply ext
    intro F t
    let f : LocalSysHom R F := ⟨fun _ g => F.map g t, fun g u => F.map_comp g u t⟩
    exact (a.nat f (X.id x)).trans (congrArg (a.app F) (F.map_id x t))
  · have uniq (A : AbGrp) (a b : A.Carrier) (h : A.add a b = A.zero) : b = A.neg a := by
      calc
        b = A.add (A.add (A.neg a) a) b := by rw [A.add_comm (A.neg a), A.add_neg, A.zero_add]
        _ = A.neg a := by rw [A.add_assoc, h, A.add_zero]
    have inv (V : LinRep trivGrp) (a : V.ab.Carrier) : V.ab.neg (V.ab.neg a) = a :=
      (uniq V.ab _ _ ((V.ab.add_comm _ _).trans (V.ab.add_neg a))).symm
    let u : LinFiberAut trivGrp := ⟨fun _ x => x, fun _ x => x, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    let v : LinFiberAut trivGrp := {
      app := fun V => V.ab.neg
      inv := fun V => V.ab.neg
      left_inv := inv
      right_inv := inv
      map_add := by
        intro V a b
        symm
        apply uniq
        rw [V.ab.add_assoc, ← V.ab.add_assoc b, V.ab.add_comm b (V.ab.neg a),
          V.ab.add_assoc (V.ab.neg a), V.ab.add_neg b, V.ab.add_zero, V.ab.add_neg]
      nat := by
        intro V W f a
        apply uniq
        rw [← f.map_add, V.ab.add_neg]
        have e := f.map_add V.ab.zero V.ab.zero
        rw [V.ab.zero_add] at e
        have h := congrArg (fun x => W.ab.add x (W.ab.neg (f.toFun V.ab.zero))) e
        rw [W.ab.add_neg, W.ab.add_assoc, W.ab.add_neg, W.ab.add_zero] at h
        exact h.symm }
    refine ⟨u, v, fun h => ?_⟩
    exact (by decide : (1 : Int) ≠ -1) (congrArg (fun w => w.app intUnitRep (1 : Int)) h)
  · intro a h
    let f : Int → Int := a.app intUnitRep
    have add (i j : Int) : f (i + j) = f i + f j := a.map_add intUnitRep i j
    change f 1 = 1 at h
    have nat (n : Nat) : f n = n := by
      induction n with
      | zero =>
        change f 0 = 0
        have e := add 0 0
        rw [add_zero] at e
        omega
      | succ n ih => rw [Nat.cast_succ, add, ih, h]
    intro n
    change f n = n
    cases n with
    | ofNat n => exact nat n
    | negSucc n =>
      have e := add (Int.negSucc n) (↑(n+1 : Nat))
      rw [show Int.negSucc n + ↑(n+1 : Nat) = 0 by omega, nat (n+1)] at e
      have z : f 0 = 0 := nat 0
      omega
  · let toP : LocalSys2 k2Z2 → LocalSys2 pt2 := fun F =>
      ⟨F.obj, F.map1, F.map1_id, F.map1_comp, fun _ _ => rfl⟩
    let fromP : LocalSys2 pt2 → LocalSys2 k2Z2 := fun F =>
      ⟨F.obj, F.map1, F.map1_id, F.map1_comp, fun _ _ => rfl⟩
    exact ⟨toP, fromP, fun _ => rfl, fun _ => rfl⟩
  · let B : OMA.S_mo_474030.Groupoid := {
      Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => false
      comp := fun a b => xor a b
      inv := fun a => a
      id_comp := fun a => by cases a <;> rfl
      comp_id := fun a => by cases a <;> rfl
      comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
      inv_comp := fun a => by cases a <;> rfl
      comp_inv := fun a => by cases a <;> rfl }
    let L : GrpdLocalSys2 k2Z2 := ⟨fun _ => B, fun b _ => b,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    exact ⟨false, true, L, (), Bool.false_ne_true, Bool.false_ne_true⟩
