import OMAStatements.S_mo_199480
import Mathlib

/-!
Odd denominators are self-inverse modulo eight. A character on odd residues
detects the symbol in the local presentation. Over the rationals apply the
Steinberg relations at five and its inverse and cancel in the presentation.
-/

open OMA.S_mo_199480 in
theorem OMA.solution : type_of% @OMA.S_mo_199480.main := by
  have sq (x : RawZ2Loc) : (x.den : ZMod 8) * x.den = 1 := by
    have h := x.den_odd
    rw [← ZMod.natCast_mod x.den 8]
    have hm : x.den % 8 = 1 ∨ x.den % 8 = 3 ∨ x.den % 8 = 5 ∨ x.den % 8 = 7 := by omega
    rcases hm with h1|h1|h1|h1 <;> rw [h1] <;> decide
  let p : Z2Loc → ZMod 8 := Quot.lift (fun x : RawZ2Loc => (x.num : ZMod 8) * x.den) (by
    intro x y h
    unfold RawZ2Loc.eqv at h
    have he := congrArg (fun z : ℤ => (z : ZMod 8)) h
    simp only [Int.cast_mul, Int.cast_natCast] at he
    linear_combination (x.den : ZMod 8) * y.den * he - (x.num : ZMod 8) * x.den * sq y +
      (y.num : ZMod 8) * y.den * sq x)
  have pm (x y : Z2Loc) : p (ringZ2Loc.mul x y) = p x * p y := by
    induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
        change ((↑(a.num * b.num) : ZMod 8) * ↑(a.den * b.den)) = (a.num : ZMod 8) * a.den * (b.num * (b.den : ZMod 8))
        rw [Int.cast_mul, Nat.cast_mul]
        ring
  have pa (x y : Z2Loc) : p (ringZ2Loc.add x y) = p x + p y := by
    induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
        change (↑(a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) : ZMod 8) * ↑(a.den * b.den) =
          (a.num : ZMod 8) * a.den + (b.num : ZMod 8) * b.den
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        linear_combination (a.num : ZMod 8) * a.den * sq b + (b.num : ZMod 8) * b.den * sq a
  have pu (u : RingUnit ringZ2Loc) : p u.val * p u.val = 1 := by
    have hu : p u.val * p u.inv = 1 := (pm u.val u.inv).symm.trans (congrArg (fun t : ringZ2Loc.Carrier => p t) u.mul_inv)
    exact (by decide : ∀ a b : ZMod 8, a * b = 1 → a * a = 1) _ _ hu
  have ns (u v : RingUnit ringZ2Loc) (h : ringZ2Loc.add u.val v.val = ringZ2Loc.one) : False := by
    have hs : p u.val + p v.val = 1 := (pa u.val v.val).symm.trans (congrArg (fun t : ringZ2Loc.Carrier => p t) h)
    exact (by decide : ∀ a b : ZMod 8, a * a = 1 → b * b = 1 → a + b ≠ 1) _ _ (pu u) (pu v) hs
  let χ (a : ZMod 8) : ZMod 2 := if a = 3 ∨ a = 5 then 1 else 0
  have cm (u v : RingUnit ringZ2Loc) :
      χ (p (u.mul v).val) = χ (p u.val) + χ (p v.val) := by
    change χ (p (ringZ2Loc.mul u.val v.val)) = _
    refine (congrArg χ (pm u.val v.val)).trans ?_
    have ht : ∀ a b : ZMod 8, a * a = 1 → b * b = 1 → χ (a * b) = χ a + χ b := by
      unfold χ
      decide
    exact ht _ _ (pu u) (pu v)
  let ev : K2Expr ringZ2Loc → ZMod 2 :=
    K2Expr.rec (motive := fun _ => ZMod 2) 0 (fun u v => χ (p u.val) * χ (p v.val))
      (fun _ _ a b => a + b) (fun _ a => -a)
  let test : MilnorK2 ringZ2Loc → ZMod 2 := Quot.lift ev (by
    intro a b h
    induction h with
    | add_assoc a b c => exact add_assoc (ev a) (ev b) (ev c)
    | add_comm a b => exact add_comm (ev a) (ev b)
    | zero_add a => exact zero_add (ev a)
    | add_left_neg a => exact neg_add_cancel (ev a)
    | add_congr_left b _ ih => exact congrArg (· + ev b) ih
    | add_congr_right a _ ih => exact congrArg (ev a + ·) ih
    | neg_congr _ ih => exact congrArg Neg.neg ih
    | bil_left u v w => exact (congrArg (· * χ (p w.val)) (cm u v)).trans (add_mul _ _ _)
    | bil_right u v w => exact (congrArg (χ (p u.val) * ·) (cm v w)).trans (mul_add _ _ _)
    | steinberg u v h => exact (ns u v h).elim)
  have hn : k2Sym z2Five (RingUnit.neg z2Five) ≠ k2Zero := by
    intro e
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg test e)
  have hq : k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Zero := by
    let a := z2LocToRat.mapUnit z2Five
    let b := z2LocToRat.mapUnit (RingUnit.neg z2Five)
    let d : RingUnit ringRatQ := ⟨a.inv, a.val, by rw [ringRatQ.mul_comm, a.mul_inv]⟩
    let c : RingUnit ringRatQ := ⟨Quot.mk _ ⟨4,5,by decide⟩, Quot.mk _ ⟨5,4,by decide⟩,
      Quot.sound (r := RawRat.eqv) (by rfl)⟩
    have unit : a.mul d = RingUnit.one ringRatQ := by
      change RingUnit.mk _ _ _ = RingUnit.mk _ _ _
      congr 1 <;> exact Quot.sound (r := RawRat.eqv) (by rfl)
    have cancel (x y : K2Expr ringRatQ)
        (e : k2Add (Quot.mk _ x) (Quot.mk _ y) = Quot.mk _ y) :
        (Quot.mk (K2Rel ringRatQ) x) = k2Zero := by
      have ez (t : K2Expr ringRatQ) : k2Add (Quot.mk _ t) k2Zero = Quot.mk _ t :=
        (Quot.sound (K2Rel.add_comm t .zero)).trans (Quot.sound (K2Rel.zero_add t))
      have en : k2Add (Quot.mk _ y) (Quot.mk _ (.neg y)) = k2Zero :=
        (Quot.sound (K2Rel.add_comm y (.neg y))).trans (Quot.sound (K2Rel.add_left_neg y))
      exact (ez x).symm.trans ((congrArg (k2Add (Quot.mk _ x)) en.symm).trans
        ((Quot.sound (K2Rel.add_assoc x y (.neg y))).symm.trans
          ((congrArg (fun t => k2Add t (Quot.mk _ (.neg y))) e).trans en)))
    have eo : k2Sym (RingUnit.one ringRatQ) c = k2Zero := by
      apply cancel (.sym (RingUnit.one ringRatQ) c) (.sym (RingUnit.one ringRatQ) c)
      exact (Quot.sound (K2Rel.bil_left (RingUnit.one ringRatQ) (RingUnit.one ringRatQ) c)).symm
    have ed : k2Sym d c = k2Zero :=
      Quot.sound (K2Rel.steinberg d c (Quot.sound (r := RawRat.eqv) (by rfl)))
    have ec : k2Sym a c = k2Zero := by
      apply cancel (.sym a c) (.sym d c)
      change k2Add (k2Sym a c) (k2Sym d c) = k2Sym d c
      have h : k2Sym (a.mul d) c = k2Add (k2Sym a c) (k2Sym d c) :=
        Quot.sound (K2Rel.bil_left a d c)
      rw [← h, unit, eo, ed]
    apply cancel (.sym a b) (.sym a c)
    exact (Quot.sound (K2Rel.bil_right a b c)).symm.trans
      ((Quot.sound (K2Rel.steinberg a (b.mul c) (Quot.sound (r := RawRat.eqv) (by rfl)))).trans ec.symm)
  exact ⟨ns, hn, hq, fun hi => hn (hi _ k2Zero hq)⟩
