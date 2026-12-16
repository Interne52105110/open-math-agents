import OMAStatements.S_mo_505948
import Mathlib

/-!
Translate representatives by the chosen lift. The two coordinates obey the
same cancellation identity. For the examples take zero differentials and
zero comparison maps over the integers, so the first coordinate descends.
-/

open OMA.S_mo_505948 in
theorem OMA.solution : type_of% @OMA.S_mo_505948.main := by
  have az (G : AbGroup) (x : G.carrier) : G.add x G.zero = x := by
    rw [G.add_comm, G.zero_add]
  have an (G : AbGroup) (x : G.carrier) : G.add x (G.neg x) = G.zero := by
    rw [G.add_comm, G.add_left_neg]
  have mz {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
    have e := f.map_add G.zero G.zero
    rw [G.zero_add] at e
    have t := congrArg (H.add (H.neg (f.toFun G.zero))) e
    rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at t
    exact t.symm
  have affine {G H : AbGroup} (f : AbHom G H) (x b : G.carrier) (v c : H.carrier) :
      H.add (H.add (f.toFun x) v) (H.neg c) =
      H.add (f.toFun (G.add x (G.neg b))) (H.add (H.add (f.toFun b) v) (H.neg c)) := by
    rw [f.map_add, H.add_assoc, H.add_assoc (f.toFun x), H.add_assoc (f.toFun b), ← H.add_assoc (f.toFun (G.neg b)),
        ← f.map_add, G.add_left_neg, mz, H.zero_add]
  have fe {A B : Chain2} {j : ChainMap2 A B} {x y : FibCocycle j}
      (e : x.alpha = y.alpha) (d : x.h = y.h) : x = y := by
    cases x
    cases y
    congr
  have self {A B : Chain2} {j : ChainMap2 A B} {n : B.deg0.carrier} (b : LiftCocycle j n) :
      normalPhi j n b (Quot.mk _ b) = fibZero j := by
    exact congrArg (Quot.mk (FibRel j)) (fe (x := diffCocycle b b) (y := fibZeroCocycle j)
      (an _ _) (an _ _))
  have law : (∀ {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE),
      (∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE)) ∧
      ((∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          pullbackFib f (normalPhi jM νM βM η)) ↔
        defect f νM νE v βM βE = fibZero jE)) := by
    intro A B C D j k f m n v b c
    have eqn (η : HoLift j m) :
        normalPhi k n c (pullbackLift f m n v η) =
        fibAdd k (pullbackFib f (normalPhi j m b η)) (defect f m n v b c) := by
      induction η using Quot.ind with
      | _ x =>
        apply congrArg (Quot.mk (FibRel k)) (a₁ := diffCocycle c (pullbackLiftCocycle f m n v x))
          (a₂ := fibAddCocycle (pullbackFibCocycle f (diffCocycle b x))
            (diffCocycle c (pullbackLiftCocycle f m n v b)))
        exact fe (affine f.fA.f0 x.xi b.xi v.xi c.xi) (affine f.fB.f1 x.h b.h v.h c.h)
    refine ⟨eqn, ?_, ?_⟩
    · intro h
      unfold defect
      refine (h (Quot.mk _ b)).trans ?_
      exact (congrArg (pullbackFib f) (self b)).trans (by
        exact congrArg (Quot.mk (FibRel k)) (fe (x := pullbackFibCocycle f (fibZeroCocycle j))
          (y := fibZeroCocycle k) (mz f.fA.f0) (mz f.fB.f1)))
    · intro h η
      rw [eqn, h]
      generalize pullbackFib f (normalPhi j m b η) = y
      induction y using Quot.ind with
      | _ x =>
        exact congrArg (Quot.mk (FibRel k)) (fe (x := fibAddCocycle x (fibZeroCocycle k))
          (y := x) (az _ _) (az _ _))
  refine ⟨?_, law, ?_, ?_⟩
  · intro A B j n b
    constructor
    · intro η
      induction η using Quot.ind with
      | _ x =>
        change Quot.mk (LiftRel j n) (shiftCocycle b (diffCocycle b x)) = Quot.mk _ x
        apply congrArg (Quot.mk (LiftRel j n))
        cases x
        simp only [shiftCocycle, diffCocycle, AbGroup.add_assoc, AbGroup.add_left_neg, az]
    · intro y
      induction y using Quot.ind with
      | _ x =>
        change Quot.mk (FibRel j) (diffCocycle b (shiftCocycle b x)) = Quot.mk _ x
        apply congrArg (Quot.mk (FibRel j))
        apply fe <;> simp only [diffCocycle, shiftCocycle, AbGroup.add_assoc, an, az]
  · intro A B C D j k f m n v b
    apply (law j k f m n v b (pullbackLiftCocycle f m n v b)).2.mpr
    exact self (pullbackLiftCocycle f m n v b)
  · let G : AbGroup := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩
    let z : AbHom G G := ⟨fun _ => 0, fun _ _ => rfl⟩
    let i : AbHom G G := ⟨id, fun _ _ => rfl⟩
    let A : Chain2 := ⟨G, G, z⟩
    let j : ChainMap2 A A := ⟨z, z, fun _ => rfl⟩
    let u : ChainMap2 A A := ⟨i, i, fun _ => rfl⟩
    let f : PullbackMap j j := ⟨u, u, fun _ => rfl, fun _ => rfl⟩
    let b : ℤ → LiftCocycle j 0 := fun x => ⟨x, 0, rfl⟩
    let L : HoLift j 0 → ℤ := Quot.lift (r := LiftRel j 0) (fun x : LiftCocycle j 0 => x.xi) (by
      intro x y h
      obtain ⟨_, e, _⟩ := h
      change (0 : ℤ) = x.xi + -y.xi at e
      exact sub_eq_zero.mp e.symm)
    let F : HoFib j → ℤ := Quot.lift (r := FibRel j) (fun x : FibCocycle j => x.alpha) (by
      intro x y h
      obtain ⟨_, e, _⟩ := h
      change (0 : ℤ) = x.alpha + -y.alpha at e
      exact sub_eq_zero.mp e.symm)
    refine ⟨⟨A,A,A,A,j,j,f,0,0,b 0,b 0,b 0,Quot.mk _ (b 0),Quot.mk _ (b 1),?_,?_,?_⟩,
      ⟨A,A,A,A,j,j,f,0,0,b 1,b 0,b 0,?_,?_⟩,
      ⟨A,A,j,1,fibZero j,Quot.mk _ (diffCocycle (b 0) (b 1)),?_,?_⟩⟩
    · exact fun h => (by decide : (0 : ℤ) ≠ 1) (congrArg L h)
    · exact fun h => (by decide : (0 : ℤ) ≠ 1) (congrArg L h)
    · exact (law j j f 0 0 (b 0) (b 0) (b 0)).2.mpr rfl
    · exact fun h => (by decide : (1 : ℤ) ≠ 0) (congrArg F h)
    · intro η
      induction η using Quot.ind with
      | _ x =>
        intro h
        have e := congrArg F h
        change (x.xi : ℤ) + 1 + -(0 : ℤ) = x.xi + -(0 : ℤ) at e
        exact (by decide : (1 : ℤ) ≠ 0) (add_left_cancel (add_right_cancel e |>.trans (add_zero (x.xi : ℤ)).symm))
    · exact fun h => (by decide : (0 : ℤ) ≠ 1) (congrArg F h)
    · intro η
      induction η using Quot.ind with
      | _ x =>
        have e := x.cond
        exact (by decide : (0 : ℤ) ≠ 0 + -1) e
