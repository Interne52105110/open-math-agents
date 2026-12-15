import OMAStatements.S_mo_165521
import Mathlib

/-!
Dimension shifting uses exactness on each side of the connecting map. In the example the middle object is the exclusive or of the outer objects, with the identity between the two nonzero groups.
-/

open OMA.S_mo_165521 in
theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  have shift (S : UnboundedProjectiveComplementSystem) (q₀ : ℕ)
      (h : LineBundleVanishingFrom S q₀) (q : ℕ) (hq : q₀ ≤ q) (F : S.ShU) :
      ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ := by
    obtain ⟨X, rfl⟩ := S.extend F
    obtain ⟨L, K, he⟩ := S.serre_gen X
    have van (n : ℕ) (hn : q₀ ≤ n) (l : List S.LineX) :
        IsTrivial (S.H n (S.res (directSum S.zeroX S.oplusX (l.map S.ofLineX)))) := by
      induction l with
      | nil =>
        rw [List.map_nil, directSum, S.res_zero]
        exact S.H_zero n
      | cons a l ih =>
        rw [List.map_cons, directSum, S.res_oplus]
        obtain ⟨i,p,_,ex,_,_⟩ := S.les (S.biproduct_exactU (S.res (S.ofLineX a))
          (S.res (directSum S.zeroX S.oplusX (l.map S.ofLineX))))
        intro b
        obtain ⟨x, rfl⟩ := (ex n b).mp (ih _)
        rw [h n hn a x, (i n).map_zero]
    obtain ⟨i,p,d,_,ex,ey⟩ := S.les (S.res_exact _ _ _ he)
    refine ⟨S.res K, d q, ?_, fun y => (ey q y).mp (van _ (by omega) L _)⟩
    intro x y e
    let A := S.H q (S.res X)
    let B := S.H (q+1) (S.res K)
    have hz : (d q).toFun (A.add x (A.neg y)) = B.zero := by
      rw [(d q).map_add, e, ← (d q).map_add, A.add_neg_cancel, (d q).map_zero]
    obtain ⟨b,hb⟩ := (ex q _).mp hz
    rw [van q hq L b, (p q).map_zero] at hb
    change A.zero = A.add x (A.neg y) at hb
    calc
      x = A.add x (A.add (A.neg y) y) := by
        rw [A.add_comm (A.neg y), A.add_neg_cancel, A.add_zero]
      _ = y := by rw [← A.add_assoc, ← hb, A.zero_add]
  refine ⟨?_, fun S h => shift S 1 h, ?_⟩
  · rintro S ⟨d,hd⟩ q₀ h q hq
    suffices ∀ n k : ℕ, q₀ ≤ k → d < k + n → ∀ F, IsTrivial (S.H k F) from
      this (d+1) q hq (by omega)
    intro n
    induction n with
    | zero => exact fun k _ hk => hd k hk
    | succ n ih =>
      intro k hk he F x
      obtain ⟨K,f,hf,_⟩ := shift S q₀ h k hk F
      exact hf _ _ ((ih (k+1) (by omega) (by omega) K _).trans f.map_zero.symm)
  · let A : AbGroup := ⟨ℤ,0,(· + ·),Neg.neg,add_assoc,zero_add,add_zero,add_comm,add_neg_cancel⟩
    let Z : AbGroup := ⟨Unit,(),fun _ _ => (),id,by intros; rfl,by intro a; cases a; rfl,
      by intro a; cases a; rfl,by intros; rfl,by intros; rfl⟩
    let H (b : Bool) := if b then A else Z
    let zeroMap (X Y : AbGroup) : AbHom X Y :=
      ⟨fun _ => Y.zero, rfl, fun _ _ => (Y.zero_add _).symm⟩
    let ident (X : AbGroup) : AbHom X X := ⟨id,rfl,fun _ _ => rfl⟩
    have left (X Y : AbGroup) : Exact (ident X) (zeroMap X Y) :=
      fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩
    have right (X Y : AbGroup) : Exact (zeroMap X Y) (ident Y) :=
      fun y => ⟨fun e => ⟨X.zero,e.symm⟩, fun ⟨_,e⟩ => e.symm⟩
    have mid (X Y : AbGroup) : Exact (zeroMap X Z) (zeroMap Z Y) :=
      fun x => ⟨fun _ => ⟨X.zero, Subsingleton.elim (α := Unit) _ _⟩, fun _ => rfl⟩
    let S : UnboundedProjectiveComplementSystem := {
      ShX := Bool
      ShU := Bool
      LineX := Empty
      ofLineX := Empty.elim
      zeroX := false
      zeroU := false
      oplusX := xor
      oplusU := xor
      ShortExactX := fun k e f => e = xor k f
      ShortExactU := fun k e f => e = xor k f
      res := id
      res_zero := rfl
      res_oplus := fun _ _ => rfl
      res_exact := fun _ _ _ e => e
      extend := fun x => ⟨x,rfl⟩
      serre_gen := fun x => ⟨[], x, by cases x <;> rfl⟩
      biproduct_exactU := fun _ _ => rfl
      H := fun _ => H
      H_zero := fun _ x => Subsingleton.elim (α := Unit) x ()
      les := by
        rintro k e f rfl
        cases k <;> cases f
        · exact ⟨fun _ => ident Z, fun _ => zeroMap Z Z, fun _ => zeroMap Z Z,
            fun _ => left Z Z, fun _ => mid Z Z, fun _ => right Z Z⟩
        · exact ⟨fun _ => zeroMap Z A, fun _ => ident A, fun _ => zeroMap A Z,
            fun _ => right Z A, fun _ => left A Z, fun _ => mid A A⟩
        · exact ⟨fun _ => ident A, fun _ => zeroMap A Z, fun _ => zeroMap Z A,
            fun _ => left A Z, fun _ => mid A A, fun _ => right Z A⟩
        · exact ⟨fun _ => zeroMap A Z, fun _ => zeroMap Z A, fun _ => ident A,
            fun _ => mid A A, fun _ => right Z A, fun _ => left A Z⟩ }
    exact ⟨S, fun _ _ x => Empty.elim x, true, fun _ _ h => one_ne_zero (α := ℤ) (h (1 : ℤ))⟩
