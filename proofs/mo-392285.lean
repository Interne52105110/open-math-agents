import OMAStatements.S_mo_392285
import Mathlib

/-!
Transport the boundary map to the cokernel and the projection to the kernel.
Sections solve the difference equation recursively. Multiplication by three
gives a vanishing limit with a nonzero class represented by constant ones.
-/

open OMA.S_mo_392285 in
theorem OMA.solution : type_of% @OMA.S_mo_392285.main := by
  have sub (A : AbGrp) (a b c : A.Carrier) :
      A.add a (A.neg b) = c ↔ a = A.add c b := by
    constructor
    · rintro rfl
      rw [A.add_assoc, A.add_left_neg, A.add_zero]
    · intro h
      rw [h, A.add_assoc, A.add_comm b, A.add_left_neg, A.add_zero]
  have inj {A B : AbGrp} (f : AbHom A B)
      (h : ∀ a, f.toFun a = B.zero → a = A.zero) :
      ∀ a b, f.toFun a = f.toFun b → a = b := by
    intro a b e
    have d := (sub A a b _).mp (rfl : A.add a (A.neg b) = _)
    have z : A.add a (A.neg b) = A.zero := h _ (by
      rw [f.map_add, e, ← f.map_add, A.add_comm b, A.add_left_neg, f.map_zero])
    rw [z, A.zero_add] at d
    exact d
  have ses : ∀ (T1 T0 : Tower) (L : FiberLES)
      (κ1 : AbIso L.P1 (CountableProd T1.obj))
      (κ0 : AbIso L.P0 (CountableProd T0.obj)),
      (∀ x, κ1.toHom.toFun (L.d1.toFun x) = (milnorDiff T1).toFun (κ1.toHom.toFun x)) →
      (∀ x, κ0.toHom.toFun (L.d0.toFun x) = (milnorDiff T0).toFun (κ0.toHom.toFun x)) →
      ∃ (ι : AbHom (TowerLim1 T1) L.Hn) (π : AbHom L.Hn (TowerLim T0)),
      IsShortExact ι π := by
    intro T U L a b ha hb
    let P := CountableProd T.obj
    let f : AbHom P L.Hn := ⟨fun x => L.bdry.toFun (a.invHom.toFun x),
      by rw [a.invHom.map_zero, L.bdry.map_zero],
      fun x y => by rw [a.invHom.map_add, L.bdry.map_add]⟩
    have bi : Function.Injective b.toHom.toFun :=
      Function.LeftInverse.injective (g := b.invHom.toFun) b.left_inv
    have kill (z : P.Carrier) : f.toFun ((milnorDiff T).toFun z) = L.Hn.zero := by
      change L.bdry.toFun (a.invHom.toFun _) = _
      have e := ha (a.invHom.toFun z)
      rw [a.right_inv] at e
      rw [← e, a.left_inv, L.exact_P1.1]
    have compat (x y : P.Carrier) (h : CokerRel (milnorDiff T) x y) :
        f.toFun x = f.toFun y := by
      obtain ⟨z, hz⟩ := h
      rw [(sub P x y _).mp hz, f.map_add, kill, L.Hn.zero_add]
    let i : AbHom (TowerLim1 T) L.Hn := {
      toFun := Quot.lift f.toFun compat
      map_zero := f.map_zero
      map_add := by
        intro x y
        induction x using Quot.ind with
        | _ u =>
          induction y using Quot.ind with
          | _ v => exact f.map_add u v }
    let p : AbHom L.Hn (TowerLim U) := {
      toFun := fun x => ⟨b.toHom.toFun (L.j.toFun x), by
        rw [← hb, L.exact_P0.1, b.toHom.map_zero]⟩
      map_zero := Subtype.ext (by
        change b.toHom.toFun (L.j.toFun L.Hn.zero) = (CountableProd U.obj).zero
        rw [L.j.map_zero, b.toHom.map_zero])
      map_add := fun x y => Subtype.ext
        ((congrArg b.toHom.toFun (L.j.map_add x y)).trans (b.toHom.map_add _ _)) }
    refine ⟨i, p, inj i ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x
      induction x using Quot.ind with
      | _ u =>
        intro h
        obtain ⟨z, hz⟩ := L.exact_P1.2 (a.invHom.toFun u) h
        apply Quot.sound
        refine ⟨a.toHom.toFun z, (sub P u P.zero _).mpr ?_⟩
        rw [← ha, hz, a.right_inv, P.add_zero]
    · intro x
      induction x using Quot.ind with
      | _ u =>
        apply Subtype.ext
        change b.toHom.toFun (L.j.toFun (L.bdry.toFun (a.invHom.toFun u))) = _
        rw [L.exact_Hn.1, b.toHom.map_zero]
        rfl
    · intro y hy
      have e : L.j.toFun y = L.P0.zero := by
        apply bi
        rw [b.toHom.map_zero]
        exact congrArg Subtype.val hy
      obtain ⟨x, hx⟩ := L.exact_Hn.2 _ e
      refine ⟨Quot.mk (CokerRel (milnorDiff T)) (a.toHom.toFun x), ?_⟩
      change L.bdry.toFun (a.invHom.toFun (a.toHom.toFun x)) = y
      rw [a.left_inv, hx]
    · intro z
      have e : L.d0.toFun (b.invHom.toFun z.val) = L.P0.zero := by
        apply bi
        rw [hb, b.right_inv, z.property, b.toHom.map_zero]
      obtain ⟨y, hy⟩ := L.exact_P0.2 _ e
      exact ⟨y, Subtype.ext ((congrArg b.toHom.toFun hy).trans (b.right_inv _))⟩
  let Z : AbGrp := ⟨Int, 0, (· + ·), Neg.neg, Int.add_assoc, Int.zero_add,
    Int.add_zero, Int.add_left_neg, Int.add_comm⟩
  refine ⟨ses, ?_, ?_, ?_, ?_⟩
  · intro T U L a b ha hb s
    have tr : IsTrivialAb (TowerLim1 T) := by
      intro x
      induction x using Quot.ind with
      | _ u =>
        let y : (n : Nat) → (T.obj n).Carrier := Nat.rec (motive := fun n => (T.obj n).Carrier)
          (T.obj 0).zero (fun n t => (s.sec n).toFun ((T.obj n).add t ((T.obj n).neg (u n))))
        apply Quot.sound
        refine ⟨y, (sub (CountableProd T.obj) u _ _).mpr ?_⟩
        rw [(CountableProd T.obj).add_zero]
        funext n
        let A := T.obj n
        change u n = A.add (y n) (A.neg ((T.trans n).toFun
          ((s.sec n).toFun (A.add (y n) (A.neg (u n))))))
        rw [s.right_inv]
        symm
        apply (sub A _ _ _).mpr
        rw [A.add_comm (u n), A.add_assoc, A.add_left_neg, A.add_zero]
    obtain ⟨i, p, _, he, hp⟩ := ses T U L a b ha hb
    refine ⟨tr, p, inj p ?_, hp⟩
    intro x h
    obtain ⟨y, rfl⟩ := he.2 x h
    rw [tr y, i.map_zero]
  · let T : Tower := ⟨fun _ => Z, fun _ =>
      ⟨fun x : Int => 3 * x, rfl, fun x y => mul_add (3 : Int) x y⟩⟩
    have descent (x : Nat → Int) (h : ∀ n, x n = 3 * x (n+1)) (n : Nat) : x n = 0 := by
      by_contra hn
      have bound (k : Nat) (i : Nat) (hi : x i ≠ 0) : k ≤ (x i).natAbs := by
        induction k generalizing i with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have e := h i
          have t := ih (i+1) (by omega)
          omega
      exact (Nat.not_succ_le_self _) (bound _ n hn)
    refine ⟨T, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      funext n
      apply descent x.val _ n
      intro i
      have e := congrFun x.property i
      change (x.val i : Int) + -(3 * x.val (i+1)) = 0 at e
      exact (show ∀ a b : Int, a + -(3*b) = 0 → a = 3*b by intros; omega) (x.val i) (x.val (i+1)) e
    · intro ht
      let F : (TowerLim1 T).Carrier → Prop := Quot.lift
        (fun x => ∃ y, (milnorDiff T).toFun y = x) (by
          rintro x y ⟨z, hz⟩
          apply propext
          constructor
          · rintro ⟨u, rfl⟩
            refine ⟨fun n => (u n : Int) - z n, ?_⟩
            funext n
            have e := congrFun hz n
            change (u n : Int) + -(3 * u (n+1)) + -y n = z n + -(3 * z (n+1)) at e
            change (u n : Int) - z n + -(3 * (u (n+1) - z (n+1))) = y n
            exact (show ∀ a b c d t : Int, a + -(3*b) + -t = c + -(3*d) →
              a - c + -(3*(b-d)) = t by intros; omega) (u n) (u (n+1)) (z n) (z (n+1)) (y n) e
          · rintro ⟨u, rfl⟩
            exact ⟨_, ((milnorDiff T).map_add z u).trans ((sub _ _ _ _).mp hz).symm⟩)
      have e : F (Quot.mk (CokerRel (milnorDiff T)) (fun _ => (1 : Int))) := by
        exact (congrArg F (ht (Quot.mk (CokerRel (milnorDiff T)) (fun _ => (1 : Int))))).mpr
          (show F (TowerLim1 T).zero from ⟨_, (milnorDiff T).map_zero⟩)
      obtain ⟨u, hu⟩ := e
      have bad := descent (fun n => 2 * (u n : Int) + 1) (by
        intro n
        have h := congrFun hu n
        change (u n : Int) + -(3 * u (n+1)) = 1 at h
        exact (show ∀ a b : Int, a + -(3*b) = 1 → 2*a+1 = 3*(2*b+1) by intros; omega)
          (u n) (u (n+1)) h) 0
      exact (show ∀ a : Int, 2*a+1 ≠ 0 by intros; omega) (u 0) bad
  · intro T P d k hk
    refine ⟨⟨fun x => ⟨k.toFun x.val, ?_⟩, Subtype.ext k.map_zero,
      fun x y => Subtype.ext (k.map_add x.val y.val)⟩, fun _ => rfl⟩
    rw [← hk, x.property, k.map_zero]
  · let T : Tower := ⟨fun _ => Z, fun _ => ⟨id, rfl, fun _ _ => rfl⟩⟩
    let P : AbGrp := ⟨Unit, (), fun _ _ => (), id, fun _ _ _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    let d : AbHom P P := ⟨id, rfl, fun _ _ => rfl⟩
    let k : AbHom P (CountableProd T.obj) := ⟨fun _ => (CountableProd T.obj).zero,
      rfl, fun _ _ => ((CountableProd T.obj).zero_add _).symm⟩
    refine ⟨T, P, d, k, fun _ => (milnorDiff T).map_zero.symm, fun _ _ _ => rfl,
      fun _ => Subtype.ext rfl, ?_⟩
    intro h
    have e := h ⟨fun _ => (1 : Int), funext fun _ => rfl⟩
    exact (by decide : (1 : Int) ≠ 0) (congrFun (congrArg Subtype.val e) 0)
