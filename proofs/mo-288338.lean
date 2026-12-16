import OMAStatements.S_mo_288338
import Mathlib

/-!
Cancel repeated summands in characteristic two. In both examples
the product is constant with value given by the invariant form.
Constant vectors are in its radical.
-/

open OMA.S_mo_288338 in
theorem OMA.solution : type_of% @OMA.S_mo_288338.main := by
  have az (V : F2Space) (x : V.Carrier) : V.add x V.zero = x := by
    rw [V.add_comm, V.zero_add]
  have ca (V : F2Space) (x y : V.Carrier) : V.add (V.add x y) y = x := by
    rw [V.add_assoc, V.add_self, az]
  have inj (V : F2Space) (x y z : V.Carrier) :
      V.add x z = V.add y z ↔ x = y :=
    ⟨fun h => by rw [← ca V x z, h, ca], fun h => by rw [h]⟩
  have sh (V : F2Space) (x y z w : V.Carrier) :
      V.add (V.add x y) (V.add z w) = V.add (V.add x z) (V.add y w) := by
    rw [V.add_assoc, ← V.add_assoc y, V.add_comm y z, V.add_assoc, V.add_assoc]
  have swap (V : F2Space) (a b x y : V.Carrier) :
      V.add a x = V.add b y ↔ V.add x y = V.add a b := by
    rw [← inj V (V.add a x) _ y, ca, V.add_assoc, V.add_comm a (V.add x y), ← inj V (V.add x y) (V.add a b) a,
      V.add_comm a b, ca V b a]
  refine ⟨?_, ?_, ?_, ?_, ⟨0, 1, ?_⟩, ?_⟩
  · intro V I S l t
    rw [rybaMul, S.axis_fixed, V.add_self, V.zero_add,
      ← inj V _ V.zero (l t (S.axis t)), V.zero_add, ca, eq_comm]
  · intro V I S l t u
    unfold rybaMul
    rw [S.form.symm (S.axis t) (S.axis u), swap, sh V (V.add _ _) _ (V.add _ _), sh V (S.act t _)]
    cases S.form.B (S.axis u) (S.axis t) <;> simp [f2Smul, V.zero_add]
  · intro V I S
    apply and_congr
    · apply forall_congr'
      intro t
      rw [rybaMul, S.axis_fixed, V.add_self, V.zero_add, zeroLam, az]
    · apply forall_congr'
      intro t
      apply forall_congr'
      intro u
      unfold rybaMul zeroLam
      rw [az, az, S.form.symm (S.axis u) (S.axis t)]
      cases S.form.B (S.axis t) (S.axis u)
      · simp [f2Smul, az]
      · simp only [f2Smul, ↓reduceIte, V.add_assoc, V.add_comm (S.axis u) (S.axis t), inj]
        simp
  · let M := rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))
    have sm (i j k : Fin 3) (c : Bool) :
        f2Smul (f2VecSpace 3) c (M i j) k = (c && decide (i ≠ j)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> cases c <;> rfl
    have form : ∀ a0 a1 a2 b0 b1 b2 : Bool,
        (xor (xor (xor false (xor (xor (xor false ((a0 && b0) && false)) ((a0 && b1) && true)) ((a0 && b2) && true))) (xor (xor (xor false ((a1 && b0) && true)) ((a1 && b1) && false)) ((a1 && b2) && true))) (xor (xor (xor false ((a2 && b0) && true)) ((a2 && b1) && true)) ((a2 && b2) && false))) =
        s3System.form.B ![a0,a1,a2] ![b0,b1,b2] := by decide +kernel
    have mul (x y : Fin 3 → Bool) : extMul M x y = fun _ => s3System.form.B x y := by
      funext k
      change (xor (xor (xor false (xor (xor (xor false (f2Smul (f2VecSpace 3) (x 0 && y 0) (M 0 0) k)) (f2Smul (f2VecSpace 3) (x 0 && y 1) (M 0 1) k)) (f2Smul (f2VecSpace 3) (x 0 && y 2) (M 0 2) k))) (xor (xor (xor false (f2Smul (f2VecSpace 3) (x 1 && y 0) (M 1 0) k)) (f2Smul (f2VecSpace 3) (x 1 && y 1) (M 1 1) k)) (f2Smul (f2VecSpace 3) (x 1 && y 2) (M 1 2) k))) (xor (xor (xor false (f2Smul (f2VecSpace 3) (x 2 && y 0) (M 2 0) k)) (f2Smul (f2VecSpace 3) (x 2 && y 1) (M 2 1) k)) (f2Smul (f2VecSpace 3) (x 2 && y 2) (M 2 2) k))) = _
      simp only [sm]
      exact form (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
    have alt : ∀ a0 a1 a2 : Bool,
        s3System.form.B ![a0,a1,a2] ![a0,a1,a2] = false := by decide
    have rad : ∀ c a0 a1 a2 : Bool,
        s3System.form.B (fun _ => c) ![a0,a1,a2] = false := by decide
    change (∀ x y, extMul M x y = extMul M y x) ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact (mul x y).trans ((funext fun _ => s3System.form.symm x y).trans (mul y x).symm)
    · intro x
      rw [mul]
      exact funext fun _ => alt (x 0) (x 1) (x 2)
    · intro t x y
      refine (congrArg (s3System.act t) (mul x y)).trans ?_
      refine Eq.trans ?_ (mul (s3System.act t x) (s3System.act t y)).symm
      exact funext fun _ => (s3System.act_form t x y).symm
    · intro x y z
      refine (mul (extMul M x y) z).trans ?_
      rw [mul x y]
      exact funext fun _ => rad _ (z 0) (z 1) (z 2)
    · intro h
      exact Bool.noConfusion (congrFun h 0)
  · intro h
    exact Bool.noConfusion (congrFun h 2)
  · let M := rybaMul d8System d8DirectLam
    have sm (i j k : Fin 4) (c : Bool) :
        f2Smul (f2VecSpace 4) c (M i j) k = (c && decide (i.val % 2 ≠ j.val % 2)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> cases c <;> rfl
    have form : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
        (xor (xor (xor (xor false (xor (xor (xor (xor false ((a0 && b0) && false)) ((a0 && b1) && true)) ((a0 && b2) && false)) ((a0 && b3) && true))) (xor (xor (xor (xor false ((a1 && b0) && true)) ((a1 && b1) && false)) ((a1 && b2) && true)) ((a1 && b3) && false))) (xor (xor (xor (xor false ((a2 && b0) && false)) ((a2 && b1) && true)) ((a2 && b2) && false)) ((a2 && b3) && true))) (xor (xor (xor (xor false ((a3 && b0) && true)) ((a3 && b1) && false)) ((a3 && b2) && true)) ((a3 && b3) && false))) =
        d8System.form.B ![a0,a1,a2,a3] ![b0,b1,b2,b3] := by decide +kernel
    have mul (x y : Fin 4 → Bool) : extMul M x y = fun _ => d8System.form.B x y := by
      funext k
      change (xor (xor (xor (xor false (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (x 0 && y 0) (M 0 0) k)) (f2Smul (f2VecSpace 4) (x 0 && y 1) (M 0 1) k)) (f2Smul (f2VecSpace 4) (x 0 && y 2) (M 0 2) k)) (f2Smul (f2VecSpace 4) (x 0 && y 3) (M 0 3) k))) (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (x 1 && y 0) (M 1 0) k)) (f2Smul (f2VecSpace 4) (x 1 && y 1) (M 1 1) k)) (f2Smul (f2VecSpace 4) (x 1 && y 2) (M 1 2) k)) (f2Smul (f2VecSpace 4) (x 1 && y 3) (M 1 3) k))) (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (x 2 && y 0) (M 2 0) k)) (f2Smul (f2VecSpace 4) (x 2 && y 1) (M 2 1) k)) (f2Smul (f2VecSpace 4) (x 2 && y 2) (M 2 2) k)) (f2Smul (f2VecSpace 4) (x 2 && y 3) (M 2 3) k))) (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (x 3 && y 0) (M 3 0) k)) (f2Smul (f2VecSpace 4) (x 3 && y 1) (M 3 1) k)) (f2Smul (f2VecSpace 4) (x 3 && y 2) (M 3 2) k)) (f2Smul (f2VecSpace 4) (x 3 && y 3) (M 3 3) k))) = _
      simp only [sm]
      exact form (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
    have alt : ∀ a0 a1 a2 a3 : Bool,
        d8System.form.B ![a0,a1,a2,a3] ![a0,a1,a2,a3] = false := by decide
    have rad : ∀ c a0 a1 a2 a3 : Bool,
        d8System.form.B (fun _ => c) ![a0,a1,a2,a3] = false := by decide
    change (∀ x y, extMul M x y = extMul M y x) ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact (mul x y).trans ((funext fun _ => d8System.form.symm x y).trans (mul y x).symm)
    · intro x
      rw [mul]
      exact funext fun _ => alt (x 0) (x 1) (x 2) (x 3)
    · intro t x y
      refine (congrArg (d8System.act t) (mul x y)).trans ?_
      refine Eq.trans ?_ (mul (d8System.act t x) (d8System.act t y)).symm
      exact funext fun _ => (d8System.act_form t x y).symm
    · intro x y z
      refine (mul (extMul M x y) z).trans ?_
      rw [mul x y]
      exact funext fun _ => rad _ (z 0) (z 1) (z 2) (z 3)
    · intro h
      exact Bool.noConfusion (congrFun h 0)
