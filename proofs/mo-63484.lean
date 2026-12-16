import OMAStatements.S_mo_63484
import Mathlib

/-!
Pair the kernel equation with arbitrary vectors. Bilinearity and preservation
of the alternating form then reduce symmetry and inversion to integer arithmetic.
-/

open OMA.S_mo_63484 in
theorem OMA.solution : type_of% @OMA.S_mo_63484.main := by
  have ker (V : SymplecticModule) (A B : SymplecticAuto V) (u : V.Carrier × V.Carrier)
      (h : InMeyerKernel A B u) (x : V.Carrier) :
      V.omega x (A.invFun u.1) - V.omega x u.1 +
      (V.omega x (B.toFun u.2) - V.omega x u.2) = 0 := by
    have hz := V.omega_add_right x V.zero V.zero
    rw [V.zero_add] at hz
    unfold InMeyerKernel smSub at h
    have e := congrArg (V.omega x) h
    simp only [V.omega_add_right, V.omega_neg_right] at e
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V A B u v hu hv
    have e := (autoInv A).map_omega u.1 v.1
    change V.omega (A.invFun u.1) (A.invFun v.1) = _ at e
    have f := B.map_omega u.2 v.2
    have a := ker V A B v hv (A.invFun u.1)
    have b := ker V A B u hu (B.toFun v.2)
    have c := ker V A B u hu v.1
    have d := ker V A B v hv u.1
    simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_right]
    rw [V.omega_skew (B.toFun v.2) (A.invFun u.1),
      V.omega_skew (B.toFun v.2) u.1, V.omega_skew (B.toFun v.2) (B.toFun u.2),
      V.omega_skew (B.toFun v.2) u.2] at b
    rw [V.omega_skew v.1 (A.invFun u.1), V.omega_skew v.1 u.1] at c
    have g := ker V A B u hu v.2
    rw [V.omega_skew v.2 (A.invFun u.1), V.omega_skew v.2 u.1, V.omega_skew v.2 u.2] at g
    rw [V.omega_skew v.2 u.2]
    omega
  · intro V B u₁ u₂ v₁ v₂
    simp only [meyerForm, smSub, B.map_add, V.omega_add_left, V.omega_add_right, V.omega_neg_right]
    constructor <;> omega
  · intro V P A B u v h
    have hz : P.toFun V.zero = V.zero := by
      have e := P.map_add V.zero V.zero
      rw [V.zero_add] at e
      have t := congrArg (fun x => V.add x (V.neg (P.toFun V.zero))) e
      rw [V.add_neg, V.add_assoc, V.add_neg, V.add_comm, V.zero_add] at t
      exact t.symm
    have hn (x : V.Carrier) : P.toFun (V.neg x) = V.neg (P.toFun x) := by
      have e := P.map_add x (V.neg x)
      rw [V.add_neg, hz] at e
      calc
        _ = V.add V.zero (P.toFun (V.neg x)) := (V.zero_add _).symm
        _ = _ := by
          rw [← V.add_neg (P.toFun x), V.add_comm (P.toFun x), V.add_assoc, ← e,
            V.add_comm, V.zero_add]
    constructor
    · have e := congrArg P.toFun h
      simp only [InMeyerKernel, smSub, autoConj, autoComp, autoInv, P.left_inv,
        P.map_add, hn, hz] at e ⊢
      exact e
    · simp only [meyerForm, smSub, autoConj, autoComp, autoInv, P.left_inv,
        ← hn, ← P.map_add, P.map_omega]
  · intro V A B u v hu hv
    constructor
    · exact (V.add_comm _ _).trans hu
    · simp only [meyerForm, autoInv, smSub, V.omega_add_right, V.omega_neg_right]
      rw [V.add_comm u.2]
      have e := ker V A B v hv (V.add u.1 u.2)
      omega
  · intro V A B u v
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have e := ker V (autoId V) B v h (V.add u.1 u.2)
      simp only [autoId, meyerForm, smSub, V.omega_add_right, V.omega_neg_right] at e ⊢
      omega
    · simp [meyerForm, autoId, smSub, V.omega_add_right, V.omega_neg_right]
    · intro h
      have e := ker V A (autoInv A) u h (A.invFun v.2)
      change V.omega _ (A.invFun u.1) - _ + (V.omega _ (A.invFun u.2) - _) = 0 at e
      have f (x y : V.Carrier) : V.omega (A.invFun x) (A.invFun y) = V.omega x y :=
        (autoInv A).map_omega x y
      rw [f, f] at e
      unfold meyerForm
      rw [V.omega_skew]
      simp only [autoInv, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left]
      omega
  · intros
    rfl
