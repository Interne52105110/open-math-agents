import OMAStatements.S_mo_490262
import Mathlib

/-!
Compute the identities in the two coordinates and divide a polynomial
with zero constant term by shifting its coefficients. A morphism is
determined by the constants and the odd generator. Its module analogue
is determined by the action of that generator, a square-zero homotopy.
-/

open OMA.S_mo_490262 in
theorem OMA.solution : type_of% @OMA.S_mo_490262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ f x y z
    simp only [koszulDiff, koszulMul, koszulAdd, koszulSign, KoszulElem.mk.injEq]
    constructor
    · simp
    constructor
    · constructor <;> ring
    constructor <;> constructor <;> ring
  · intro A _
    refine ⟨fun p h n => h (n+1), ?_, ?_⟩
    · intro a
      exact ⟨⟨fun n => if n = 0 then a else 0,
        1, fun n hn => if_neg (by omega)⟩, rfl⟩
    · intro p
      constructor
      · intro hp
        obtain ⟨N, hN⟩ := p.bound
        refine ⟨⟨fun n => p.coeff (n+1), N, fun n hn => hN _ (by omega)⟩, ?_⟩
        rintro (_ | n)
        · exact hp.symm
        · rfl
      · rintro ⟨q, hq⟩
        exact (hq 0).symm
  · intro B _ f D
    let _ := D.inst
    have ha (x y : D.carrier) : D.inst.add x y = x + y := rfl
    have hm (x y : D.carrier) : D.inst.mul x y = x * y := rfl
    have hz0 : D.inst.zero = 0 := rfl
    have sa (x y : D.carrier) : D.sign (x+y) = D.sign x + D.sign y := D.sign_add x y
    have sm (x y : D.carrier) : D.sign (x*y) = D.sign x * D.sign y := D.sign_mul x y
    have da (x y : D.carrier) : D.diff (x+y) = D.diff x + D.diff y := D.diff_add x y
    have dm (x y : D.carrier) : D.diff (x*y) = D.diff x * y + D.sign x * D.diff y :=
      D.leibniz x y
    let toMor (P : PushoutPair B f D) : KoszulCDGAMor B f D := {
      toFun := fun x => P.phi x.deg0 + P.phi x.degNeg1 * P.eps
      map_one := by change _ = (1 : D.carrier); simp
      map_add := by
        intro x y
        simp only [koszulAdd, map_add, ha]
        ring
      map_mul := by
        intro x y
        simp only [koszulMul, map_mul, map_add, hm]
        have hs : P.eps * P.eps = 0 := P.eps_sq
        linear_combination -(P.phi x.degNeg1 * P.phi y.degNeg1) * hs
      map_sign := by
        intro x
        have he : D.sign P.eps = -P.eps := P.eps_odd
        rw [sa, sm, P.phi_even, P.phi_even, he]
        simp [koszulSign]
      map_diff := by
        intro x
        rw [da, dm, P.phi_closed, P.phi_closed, P.phi_even, P.eps_diff, hz0]
        simp [koszulDiff, mul_comm] }
    let toPair (g : KoszulCDGAMor B f D) : PushoutPair B f D := by
      have hz : g.toFun ⟨0, 0⟩ = 0 := by
        have h := g.map_add ⟨0, 0⟩ ⟨0, 0⟩
        simp [koszulAdd, ha] at h
        exact h
      refine {
        phi := {
          toFun := fun b => g.toFun ⟨b, 0⟩
          map_one' := g.map_one
          map_zero' := hz
          map_add' := fun a b => by simpa [koszulAdd, ha] using g.map_add ⟨a, 0⟩ ⟨b, 0⟩
          map_mul' := fun a b => by simpa [koszulMul, hm] using g.map_mul ⟨a, 0⟩ ⟨b, 0⟩ }
        phi_even := ?_
        phi_closed := ?_
        eps := g.toFun ⟨0, 1⟩
        eps_odd := ?_
        eps_sq := ?_
        eps_diff := ?_ }
      · intro b
        change D.sign (g.toFun ⟨b, 0⟩) = g.toFun ⟨b, 0⟩
        rw [← g.map_sign]
        simp [koszulSign]
      · intro b
        change D.diff (g.toFun ⟨b, 0⟩) = 0
        rw [← g.map_diff]
        simp [koszulDiff, hz]
      · rw [← g.map_sign]
        apply eq_neg_of_add_eq_zero_left
        rw [← ha, ← g.map_add]
        simp [koszulAdd, koszulSign, hz]
      · rw [← g.map_mul]
        simp [koszulMul, hz, hz0]
      · rw [← g.map_diff]
        change g.toFun (koszulDiff f ⟨0, 1⟩) = g.toFun ⟨f, 0⟩
        simp [koszulDiff]
    refine ⟨toMor, toPair, fun _ _ => rfl, ?_, ?_⟩
    · intro g x
      change g.toFun ⟨x.deg0, 0⟩ + g.toFun ⟨x.degNeg1, 0⟩ * g.toFun ⟨0, 1⟩ = _
      rw [← hm, ← g.map_mul, ← ha, ← g.map_add]
      simp [koszulMul, koszulAdd]
    · intro P
      constructor
      · intro b
        change P.phi b + P.phi 0 * P.eps = P.phi b
        simp
      · change P.phi 0 + P.phi 1 * P.eps = P.eps
        simp
  · intro B _ f
    let act (M : BDGMod B) (H : NullHomotopy B f M) : KoszulDGAction B f M := {
      act0 := M.smul
      act1 := fun n b x => M.smul (n-1) b (H.h n x)
      act0_eq := fun _ _ _ => rfl
      act1_add := by intros; rw [H.h_add, M.smul_add]
      act1_smul := by intros; rw [M.mul_smul]
      act1_comm := by
        intro n a b x
        rw [H.h_smul, ← M.mul_smul, mul_comm a b, M.mul_smul]
      act1_sq := by intros; rw [H.h_smul, H.h_sq, M.smul_zero, M.smul_zero]
      leibniz := by
        intro n b x
        let _ := M.inst (n-1+1)
        have h := H.homotopy n (M.smul n b x)
        rw [H.h_smul, M.d_smul n b x, H.h_smul, ← M.mul_smul n f b x] at h
        have aux (a b c : M.obj (n-1+1)) (e : (M.inst (n-1+1)).add a b = c) :
            a = (M.inst (n-1+1)).add c ((M.inst (n-1+1)).neg b) := by
          change a + b = c at e
          change a = c + -b
          rw [← e, add_neg_cancel_right]
        exact aux _ _ _ h }
    let hom (M : BDGMod B) (K : KoszulDGAction B f M) : NullHomotopy B f M := {
      h := fun n => K.act1 n 1
      h_add := fun n => K.act1_add n 1
      h_smul := fun n => K.act1_comm n 1
      h_sq := fun n => K.act1_sq n 1 1
      homotopy := by
        intro n x
        let _ := M.inst (n-1+1)
        have h := K.leibniz n 1 x
        rw [mul_one] at h
        rw [h]
        have aux (a b : M.obj (n-1+1)) :
            (M.inst (n-1+1)).add ((M.inst (n-1+1)).add a ((M.inst (n-1+1)).neg b)) b = a := by
          change a + -b + b = a
          rw [add_assoc, neg_add_cancel, add_zero]
        exact aux _ _ }
    refine ⟨act, hom, fun _ _ _ _ _ => rfl, fun M H n x => M.one_smul _ (H.h n x), ?_, ?_⟩
    · intro M K n b x
      exact (K.act1_smul n b 1 x).symm.trans (by rw [mul_one])
    · intro M N H J φ hφ
      constructor
      · intro h n x
        have e := h n 1 x
        change φ _ (M.smul _ 1 (H.h n x)) = N.smul _ 1 (J.h n (φ n x)) at e
        rwa [M.one_smul, N.one_smul] at e
      · intro h n b x
        change φ _ (M.smul _ b (H.h n x)) = N.smul _ b (J.h n (φ n x))
        rw [hφ, h]
