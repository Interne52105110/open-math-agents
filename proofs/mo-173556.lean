import OMAStatements.S_mo_173556
import Mathlib

/-!
Use the diagonal and antidiagonal actions separately. Cancel common powers of 2+i and 2-i, then distinguish their positive powers by evaluating i at 2 modulo 5.
-/

open OMA.S_mo_173556 in
theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ σ χ
    have neg (x : E) : σ.conj (-x) = -σ.conj x := by
      have z := σ.map_add 0 0
      rw [add_zero] at z
      have hz := add_left_cancel (z.symm.trans (add_zero _).symm)
      apply eq_neg_of_add_eq_zero_left
      rw [← σ.map_add, neg_add_cancel, hz]
    let U := {z : E // z ≠ 0}
    let M (u v : U) : U := ⟨u.val * v.val, mul_ne_zero u.property v.property⟩
    let N (u : U) : U := ⟨-u.val, neg_ne_zero.mpr u.property⟩
    have cm (u v : U) : conjUnit σ (M u v) = M (conjUnit σ u) (conjUnit σ v) :=
      Subtype.ext (σ.map_mul _ _)
    have cn (u : U) : conjUnit σ (N u) = N (conjUnit σ u) := Subtype.ext (neg _)
    have cc (u : U) : conjUnit σ (conjUnit σ u) = u := Subtype.ext (σ.invol _)
    have c1 : conjUnit σ ⟨1,one_ne_zero⟩ = ⟨1,one_ne_zero⟩ := Subtype.ext σ.map_one
    have mm (u v : U) : χ.toFun (M u v) = χ.toFun u * χ.toFun v := χ.map_mul _ _
    have mn (u : U) : χ.toFun (N u) =
        χ.toFun ⟨-1,neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun u := by
      rw [← χ.map_mul]
      apply congrArg χ.toFun
      exact Subtype.ext (neg_one_mul _).symm
    refine ⟨?_, by simp [indWeilParam,c1,χ.map_one], ?_⟩
    · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨c,w⟩
      cases a <;> cases b <;> cases c <;>
        refine Prod.ext rfl (Subtype.ext ?_) <;>
        simp [weilMul, σ.map_mul, neg, σ.invol, mul_assoc]
    · rintro ⟨a,u⟩ ⟨b,v⟩
      cases a <;> cases b
      · change indWeilParam σ χ (false,M u v) = _
        simp [indWeilParam,mat2Mul,cm,mm]
      · change indWeilParam σ χ (true,M (conjUnit σ u) v) = _
        simp [indWeilParam,mat2Mul,cm,mm,cc,mul_left_comm]
      · change indWeilParam σ χ (true,M u v) = _
        simp [indWeilParam,mat2Mul,cm,mm,mul_assoc]
      · change indWeilParam σ χ (false,N (M (conjUnit σ u) v)) = _
        simp [indWeilParam,mat2Mul,cn,cm,cc,mn,mm,mul_assoc,mul_left_comm]
  · intro E F _ _ σ χ
    constructor
    · rintro ⟨z,hz⟩ ⟨x,y⟩ hv h
      have e := h (false,z)
      have f := h (true,⟨1,one_ne_zero⟩)
      simp [indWeilParam,mat2Apply,χ.map_one] at e f
      have t : x * y * (χ.toFun z - χ.toFun (conjUnit σ z)) = 0 := by
        linear_combination -e
      rcases mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr hz)) with hx|hy
      · subst x
        simp [χ.ne_zero] at f
        exact hv (Prod.ext rfl f)
      · subst y
        simp at f
        exact hv (Prod.ext f rfl)
    · rintro h ⟨s,hs⟩ ir
      apply ir (s,1) (by simp)
      rintro ⟨b,z⟩
      cases b <;> simp [indWeilParam,mat2Apply,← h,← hs,mul_assoc,mul_left_comm,mul_comm]
  · intro E F _ _ σ χ
    have cc (u) : conjUnit σ (conjUnit σ u) = u := Subtype.ext (σ.invol _)
    refine ⟨by simp [mat2Apply,indWeilParam], ?_, ?_⟩
    · intro z
      simp [mat2Mul,indWeilParam,cc,mul_comm]
    · rintro ⟨b,z⟩
      cases b <;> simp [mat2Mul,indWeilParam,mat2Scale,weilSgn]
  · let a : ℤ × ℤ := (2,1)
    let b := gaussConj a
    have step (p q : ℕ) :
        gaussMul (gaussPow a (p+1)) (gaussPow b (q+1)) =
        (5 * (gaussMul (gaussPow a p) (gaussPow b q)).1,
         5 * (gaussMul (gaussPow a p) (gaussPow b q)).2) := by
      simp only [gaussPow]
      apply Prod.ext <;> simp [gaussMul,b,a,gaussConj] <;> ring
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ev (z : ℤ × ℤ) : ZMod 5 := z.1 + 2 * (z.2 : ZMod 5)
    have hp (z) (n) : ev (gaussPow z n) = ev z ^ n := by
      induction n with
      | zero => simp [ev,gaussPow]
      | succ n ih =>
        rw [pow_succ', ← ih, gaussPow]
        simp only [ev,gaussMul,Int.cast_add,Int.cast_mul,Int.cast_sub]
        have h5 : (5 : ZMod 5) = 0 := by decide
        linear_combination -((z.2 : ZMod 5) * ((gaussPow z n).2 : ZMod 5) * h5)
    have diff (n : ℕ) : gaussPow a (n+1) ≠ gaussPow b (n+1) := by
      intro h
      have e := congrArg ev h
      rw [hp,hp,show ev b = 0 by unfold ev b a gaussConj; decide,zero_pow (by omega)] at e
      exact pow_ne_zero _ (show ev a ≠ 0 by unfold ev a; decide) e
    intro p q
    refine ⟨fun h => ?_, by rintro rfl; exact fun _ _ => rfl⟩
    have e := h a (by unfold a; decide)
    change gaussMul (gaussPow a p) (gaussPow b q) =
      gaussMul (gaussPow a q) (gaussPow b p) at e
    clear h
    induction p generalizing q with
    | zero =>
      cases q with
      | zero => rfl
      | succ q =>
        exfalso
        apply diff q
        simpa [gaussPow,gaussMul] using e.symm
    | succ p ih =>
      cases q with
      | zero =>
        exfalso
        apply diff p
        simpa [gaussPow,gaussMul] using e
      | succ q =>
        rw [step,step,Prod.mk.injEq] at e
        exact congrArg Nat.succ (ih q (Prod.ext (by linarith [e.1]) (by linarith [e.2])))
