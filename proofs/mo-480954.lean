import OMAStatements.S_mo_480954
import Mathlib

/-!
Every `AbGrp` is turned into a Mathlib `AddCommGroup` (with `nsmul` given by `abNsmul`), which
gives the basic group identities and the fact that homomorphisms preserve zero, differences and
multiples. Part 1 is the five lemma, part 2 builds the induced map on `Gr0` and an explicit
exponential sequence made of trivial groups and `Z`, part 3 is a diagram chase, and part 4 uses
Bezout identities over `Z` and modular inverses in `Fin p`.
-/

open OMA.S_mo_480954 in
theorem OMA.solution : type_of% @OMA.S_mo_480954.main := by
  let zs : (A : AbGrp) → ℤ → A.Carrier → A.Carrier := fun A m a =>
    match m with
    | Int.ofNat n => abNsmul A n a
    | Int.negSucc n => A.neg (abNsmul A (n + 1) a)
  let mkI : (A : AbGrp) → AddCommGroup A.Carrier := fun A =>
    { add := A.add
      zero := A.zero
      neg := A.neg
      add_assoc := A.add_assoc
      zero_add := A.zero_add
      add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
      nsmul := fun n a => abNsmul A n a
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zs A
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := A.add_left_neg
      add_comm := A.add_comm }
  have TK : ∀ A : AbGrp, (∀ a, A.add a A.zero = a) ∧ (∀ a, abSub A a a = A.zero) ∧
      (∀ a b, abSub A a b = A.zero → a = b) ∧ (∀ a b, A.add (abSub A a b) b = a) ∧
      (∀ a b, A.add b (abSub A a b) = a) ∧ (∀ a b, A.neg (abSub A a b) = abSub A b a) ∧
      (∀ a b c, A.add (abSub A a b) (abSub A b c) = abSub A a c) ∧
      (∀ a, abSub A a A.zero = a) := by
    intro A
    let _ := mkI A
    refine ⟨fun a => ?_, fun a => ?_, fun a b h => ?_, fun a b => ?_, fun a b => ?_,
      fun a b => ?_, fun a b c => ?_, fun a => ?_⟩
    · show a + 0 = a
      abel
    · show a + -a = 0
      abel
    · exact sub_eq_zero.mp (show a - b = 0 from h)
    · show a + -b + b = a
      abel
    · show b + (a + -b) = a
      abel
    · show -(a + -b) = b + -a
      abel
    · show a + -b + (b + -c) = a + -c
      abel
    · show a + -0 = a
      abel
  have HK : ∀ (A B : AbGrp) (f : AbHom A B), f.toFun A.zero = B.zero ∧
      (∀ a b, f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b)) ∧
      (∀ n a, f.toFun (abNsmul A n a) = abNsmul B n (f.toFun a)) := by
    intro A B f
    have hz : f.toFun A.zero = B.zero := by
      have h := f.map_add A.zero A.zero
      rw [A.zero_add] at h
      let _ := mkI B
      have h' : f.toFun A.zero = f.toFun A.zero + f.toFun A.zero := h
      calc f.toFun A.zero = (f.toFun A.zero + f.toFun A.zero) + -f.toFun A.zero := by abel
        _ = f.toFun A.zero + -f.toFun A.zero := by rw [← h']
        _ = 0 := by abel
    have hs : ∀ a b, f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b) := by
      intro a b
      have h := f.map_add (abSub A a b) b
      rw [(TK A).2.2.2.1 a b] at h
      let _ := mkI B
      have h' : f.toFun a = f.toFun (abSub A a b) + f.toFun b := h
      show f.toFun (abSub A a b) = f.toFun a + -f.toFun b
      rw [h']
      abel
    have hn : ∀ n a, f.toFun (abNsmul A n a) = abNsmul B n (f.toFun a) := by
      intro n a
      induction n with
      | zero => exact hz
      | succ k ih =>
        show f.toFun (A.add (abNsmul A k a) a) = B.add (abNsmul B k (f.toFun a)) (f.toFun a)
        rw [f.map_add, ih]
    exact ⟨hz, hs, hn⟩
  have NK : ∀ A : AbGrp,
      (∀ n a b, abNsmul A n (A.add a b) = A.add (abNsmul A n a) (abNsmul A n b)) ∧
      (∀ n, abNsmul A n A.zero = A.zero) ∧
      (∀ n a b, abNsmul A n (abSub A a b) = abSub A (abNsmul A n a) (abNsmul A n b)) := by
    intro A
    let _ := mkI A
    refine ⟨fun n a b => ?_, fun n => ?_, fun n a b => ?_⟩
    · show n • (a + b) = n • a + n • b
      rw [nsmul_add]
    · show n • (0 : A.Carrier) = 0
      rw [nsmul_zero]
    · show n • (a - b) = n • a - n • b
      rw [nsmul_sub]
  have five : ∀ (A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGrp)
      (a1 : AbHom A1 A2) (a2 : AbHom A2 A3) (a3 : AbHom A3 A4) (a4 : AbHom A4 A5)
      (b1 : AbHom B1 B2) (b2 : AbHom B2 B3) (b3 : AbHom B3 B4) (b4 : AbHom B4 B5)
      (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) (f3 : AbHom A3 B3) (f4 : AbHom A4 B4)
      (f5 : AbHom A5 B5),
      IsExactAt a1 a2 → IsExactAt a2 a3 → IsExactAt a3 a4 →
      IsExactAt b1 b2 → IsExactAt b2 b3 → IsExactAt b3 b4 →
      (∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x)) →
      (∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x)) →
      (∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x)) →
      (∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x)) →
      IsSurj f1 → IsBij f2 → IsBij f4 → IsInj f5 → IsBij f3 := by
    intro A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 a1 a2 a3 a4 b1 b2 b3 b4 f1 f2 f3 f4 f5
      eA2 eA3 eA4 eB2 eB3 eB4 s1 s2 s3 s4 hf1 hf2 hf4 hf5
    obtain ⟨hf2i, hf2s⟩ := hf2
    obtain ⟨hf4i, hf4s⟩ := hf4
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have hd : f3.toFun (abSub A3 x y) = B3.zero := by
        rw [(HK _ _ f3).2.1, hxy, (TK B3).2.1]
      have h2 : a3.toFun (abSub A3 x y) = A4.zero := by
        apply hf4i
        rw [s3, hd, (HK _ _ b3).1, (HK _ _ f4).1]
      obtain ⟨u, hu⟩ := eA3.2 _ h2
      have h3 : b2.toFun (f2.toFun u) = B3.zero := by rw [← s2, hu, hd]
      obtain ⟨v, hv⟩ := eB2.2 _ h3
      obtain ⟨w, hw⟩ := hf1 v
      have h5 : a1.toFun w = u := by
        apply hf2i
        rw [s1, hw, hv]
      have h6 : abSub A3 x y = A3.zero := by rw [← hu, ← h5, eA2.1 w]
      exact (TK A3).2.2.1 x y h6
    · obtain ⟨p, hp⟩ := hf4s (b3.toFun z)
      have h1 : a4.toFun p = A5.zero := by
        apply hf5
        rw [s4, hp, eB4.1 z, (HK _ _ f5).1]
      obtain ⟨q, hq⟩ := eA4.2 p h1
      have h2 : b3.toFun (abSub B3 z (f3.toFun q)) = B4.zero := by
        rw [(HK _ _ b3).2.1, ← s3, hq, hp, (TK B4).2.1]
      obtain ⟨r, hr⟩ := eB3.2 _ h2
      obtain ⟨s, hs⟩ := hf2s r
      refine ⟨A3.add q (a2.toFun s), ?_⟩
      rw [f3.map_add, s2, hs, hr, (TK B3).2.2.2.2.1]
  have P3a : ∀ {A B : AbGrp} (φ : AbHom A B) (n : Nat),
      IsModNBij φ n → HasUniqNDivKerCoker φ n := by
    intro A B φ n hM
    obtain ⟨i1, i2, i3, i4⟩ := hM
    obtain ⟨_, hs, hn⟩ := HK A B φ
    obtain ⟨_, _, _, _, _, _, _, As0⟩ := TK A
    obtain ⟨_, Bss, _, Bsa, Bas, _, _, _⟩ := TK B
    obtain ⟨_, _, Ansub⟩ := NK A
    obtain ⟨_, Bn0, Bnsub⟩ := NK B
    refine ⟨fun x hx hnx => i1 x hnx hx, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨x1, hx1⟩ := i3 x ⟨B.zero, by rw [hx, Bn0]⟩
      have h1 : abNsmul B n (φ.toFun x1) = B.zero := by rw [← hn, hx1, hx]
      obtain ⟨x2, hx2n, hx2⟩ := i2 _ h1
      refine ⟨abSub A x1 x2, ?_, ?_⟩
      · rw [hs, hx2, Bss]
      · rw [Ansub, hx1, hx2n, As0]
    · rintro y ⟨a, ha⟩
      obtain ⟨a1, ha1⟩ := i3 a ⟨y, ha.symm⟩
      have h1 : abNsmul B n (abSub B y (φ.toFun a1)) = B.zero := by
        rw [Bnsub, ← hn, ha1, ← ha, Bss]
      obtain ⟨x, _, hx⟩ := i2 _ h1
      exact ⟨A.add a1 x, by rw [φ.map_add, hx, Bas]⟩
    · intro y
      obtain ⟨x, y', hy'⟩ := i4 y
      exact ⟨y', x, by rw [hy', Bsa]⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨P3a, ?_⟩, ?_⟩
  · intro E
    constructor
    · intro h1 h2 h3 h4
      exact five _ _ _ _ _ _ _ _ _ _ E.y1 E.y2 E.y3 E.y4 E.x1 E.x2 E.x3 E.x4 E.fH1Z E.fH1O
        E.fPic E.fH2Z E.fH2O E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3 E.sq1 E.sq2 E.sq3 E.sq4
        h1 h2 h3 h4
    · intro h1 h2 h3 h4
      have hb := five _ _ _ _ _ _ _ _ _ _ E.y4 E.y5 E.y6 E.y7 E.x4 E.x5 E.x6 E.x7 E.fH2Z E.fH2O
        E.fH2Os E.fH3Z E.fH3O E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6 E.sq4 E.sq5 E.sq6 E.sq7
        h1 h2 h3 h4
      refine ⟨hb, fun x y _ _ hxy => hb.1 x y hxy, ?_⟩
      rintro y ⟨n, hn, hy⟩
      obtain ⟨x, rfl⟩ := hb.2 y
      refine ⟨x, ⟨n, hn, hb.1 _ _ ?_⟩, rfl⟩
      rw [(HK _ _ E.fH2Os).2.2, hy, (HK _ _ E.fH2Os).1]
  · intro W V T hT
    obtain ⟨Ti, Ts⟩ := hT
    obtain ⟨_, Vss, _, _, _, Vneg, Vtr, _⟩ := TK V.ambient
    have eqv : ∀ a b, Relation.EqvGen (Gr0Rel V) a b → Gr0Rel V a b := by
      intro a b h
      induction h with
      | rel x y hxy => exact hxy
      | refl x =>
        show V.F1 (abSub V.ambient x x)
        rw [Vss]
        exact V.F1_zero
      | symm x y _ ih =>
        show V.F1 (abSub V.ambient y x)
        rw [← Vneg x y]
        exact V.F1_neg _ ih
      | trans x y z _ _ ih1 ih2 =>
        show V.F1 (abSub V.ambient x z)
        rw [← Vtr x y z]
        exact V.F1_add _ _ ih1 ih2
    have hrel : ∀ a b, Gr0Rel W a b → Gr0Rel V (T.map.toFun a) (T.map.toFun b) := by
      intro a b h
      show V.F1 (abSub V.ambient (T.map.toFun a) (T.map.toFun b))
      rw [← (HK _ _ T.map).2.1]
      exact T.pres_F1 _ h
    refine ⟨Quot.lift (fun w => (Quot.mk (Gr0Rel V) (T.map.toFun w) : Gr0 V))
      (fun a b h => Quot.sound (hrel a b h)), fun w => rfl, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Quot.exists_rep x
      obtain ⟨b, rfl⟩ := Quot.exists_rep y
      have h1 : Gr0Rel V (T.map.toFun a) (T.map.toFun b) := eqv _ _ (Quot.eqvGen_exact hxy)
      obtain ⟨w', hw'F, hw'⟩ := T.strict_F1 (abSub W.ambient a b)
        (by rw [(HK _ _ T.map).2.1]; exact h1)
      have hw : w' = abSub W.ambient a b := Ti _ _ hw'
      apply Quot.sound
      show W.F1 (abSub W.ambient a b)
      rw [← hw]
      exact hw'F
    · intro y
      obtain ⟨v, rfl⟩ := Quot.exists_rep y
      obtain ⟨w, hw⟩ := Ts v
      exact ⟨Quot.mk (Gr0Rel W) w, congrArg (Quot.mk (Gr0Rel V)) hw⟩
  · let U : AbGrp :=
      { Carrier := Unit
        zero := ()
        add := fun _ _ => ()
        neg := fun _ => ()
        add_assoc := fun _ _ _ => rfl
        add_comm := fun _ _ => rfl
        zero_add := fun _ => rfl
        add_left_neg := fun _ => rfl }
    let tU : (A : AbGrp) → AbHom A U := fun _ => { toFun := fun _ => (), map_add := fun _ _ => rfl }
    let zI : AbHom U intAbGrp := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
    let iI : AbHom intAbGrp intAbGrp := { toFun := fun x => x, map_add := fun _ _ => rfl }
    have eUU : ∀ (A : AbGrp) (g : AbHom A U), IsExactAt g (tU U) :=
      fun A _ => ⟨fun _ => rfl, fun _ _ => ⟨A.zero, rfl⟩⟩
    let E : ExpSeqMor :=
      { H1Z_Y := U
        H1O_Y := intAbGrp
        Pic_Y := intAbGrp
        H2Z_Y := U
        H2O_Y := U
        H2Os_Y := U
        H3Z_Y := U
        H3O_Y := U
        H1Z_X := U
        H1O_X := U
        Pic_X := U
        H2Z_X := U
        H2O_X := U
        H2Os_X := U
        H3Z_X := U
        H3O_X := U
        y1 := zI
        y2 := iI
        y3 := tU _
        y4 := tU _
        y5 := tU _
        y6 := tU _
        y7 := tU _
        x1 := tU _
        x2 := tU _
        x3 := tU _
        x4 := tU _
        x5 := tU _
        x6 := tU _
        x7 := tU _
        exY1 := ⟨fun _ => rfl, fun _ hy => ⟨(), hy.symm⟩⟩
        exY2 := ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
        exY3 := eUU _ _
        exY4 := eUU _ _
        exY5 := eUU _ _
        exY6 := eUU _ _
        exX1 := eUU _ _
        exX2 := eUU _ _
        exX3 := eUU _ _
        exX4 := eUU _ _
        exX5 := eUU _ _
        exX6 := eUU _ _
        fH1Z := tU _
        fH1O := tU _
        fPic := tU _
        fH2Z := tU _
        fH2O := tU _
        fH2Os := tU _
        fH3Z := tU _
        fH3O := tU _
        sq1 := fun _ => rfl
        sq2 := fun _ => rfl
        sq3 := fun _ => rfl
        sq4 := fun _ => rfl
        sq5 := fun _ => rfl
        sq6 := fun _ => rfl
        sq7 := fun _ => rfl }
    refine ⟨E, ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩, ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩,
      ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩, ?_, ?_⟩
    · intro h
      exact (by decide : (0 : Int) ≠ 1) (h (0 : Int) (1 : Int) rfl)
    · intro h
      exact (by decide : (0 : Int) ≠ 1) (h (0 : Int) (1 : Int) rfl)
  · intro n K hU h1 h2 hB
    obtain ⟨_, fUs⟩ := hU
    obtain ⟨f1i, f1s⟩ := h1
    obtain ⟨f2i, f2s⟩ := h2
    have hM : IsModNBij K.fPic n := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a hna hfa
        obtain ⟨h, rfl⟩ := K.k1Y_surj_tors a hna
        have e1 : K.qX1.toFun (K.fH1mu.toFun h) = K.Pic_X.zero := by
          rw [← K.sq1b]
          exact hfa
        obtain ⟨u', hu'⟩ := K.k1X_exact.2 _ e1
        obtain ⟨u, rfl⟩ := fUs u'
        have e2 : K.iY1.toFun u = h := f1i _ _ (by rw [K.sq1a]; exact hu')
        rw [← e2]
        exact K.k1Y_exact.1 u
      · intro b hb
        obtain ⟨h', rfl⟩ := K.k1X_surj_tors b hb
        obtain ⟨h, rfl⟩ := f1s h'
        exact ⟨K.qY1.toFun h, K.k1Y_im_tors h, K.sq1b h⟩
      · intro a ha
        apply (K.k2Y_ker a).1
        have e1 : K.iX2.toFun (K.fPic.toFun a) = K.H2mu_X.zero := (K.k2X_ker _).2 ha
        apply f2i
        rw [K.sq2a, e1, (HK _ _ K.fH2mu).1]
      · intro b
        obtain ⟨h, hh⟩ := f2s (K.iX2.toFun b)
        have e1 : K.fBrTors.toFun (K.qY2.toFun h) = K.fBrTors.toFun K.BrTors_Y.zero := by
          rw [K.sq2b, hh, K.k2X_exact.1 b, (HK _ _ K.fBrTors).1]
        obtain ⟨a, ha⟩ := K.k2Y_exact.2 h (hB _ _ e1)
        refine ⟨a, (K.k2X_ker _).1 ?_⟩
        rw [(HK _ _ K.iX2).2.1, ← K.sq2a, ha, hh, (TK K.H2mu_X).2.1]
    exact ⟨hM, P3a _ n hM⟩
  · intro p hp
    have hZ : ∀ (n : Nat) (x : Int), abNsmul intAbGrp n x = (n : ℤ) * x := by
      intro n x
      induction n with
      | zero =>
        show (0 : ℤ) = ((0 : ℕ) : ℤ) * x
        simp
      | succ k ih =>
        show Int.add (abNsmul intAbGrp k x) x = ((k + 1 : ℕ) : ℤ) * x
        rw [ih]
        show (k : ℤ) * x + x = ((k + 1 : ℕ) : ℤ) * x
        push_cast
        ring
    have hF : ∀ (n : Nat) (x : Fin p),
        (abNsmul (zmodAbGrp p hp) n x).val = n * x.val % p := by
      intro n x
      induction n with
      | zero =>
        show 0 = 0 * x.val % p
        rw [Nat.zero_mul, Nat.zero_mod]
      | succ k ih =>
        show ((abNsmul (zmodAbGrp p hp) k x).val + x.val) % p = (k + 1) * x.val % p
        rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
    have hP : ∀ (n : Nat) (z : Int × Fin p),
        abNsmul (prodAbGrp intAbGrp (zmodAbGrp p hp)) n z =
          (abNsmul intAbGrp n z.1, abNsmul (zmodAbGrp p hp) n z.2) := by
      intro n z
      induction n with
      | zero => rfl
      | succ k ih =>
        show (prodAbGrp intAbGrp (zmodAbGrp p hp)).add
          (abNsmul (prodAbGrp intAbGrp (zmodAbGrp p hp)) k z) z = _
        rw [ih]
        rfl
    have hZ0 : ∀ (n : ℕ) (x : Int), 0 < n → abNsmul intAbGrp n x = intAbGrp.zero → x = 0 := by
      intro n x hn hx
      have h' : (n : ℤ) * x = 0 := (hZ n x).symm.trans hx
      exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hn.ne')
    have hZn0 : ∀ (n : ℕ), abNsmul intAbGrp n (0 : Int) = intAbGrp.zero := by
      intro n
      rw [hZ]
      show (n : ℤ) * 0 = 0
      simp
    have hZ3 : ∀ (n : ℕ) (x y : Int), IsCoprime (n : ℤ) (p : ℤ) →
        abNsmul intAbGrp n y = Int.mul (p : ℤ) x → ∃ z : Int, abNsmul intAbGrp n z = x := by
      intro n x y hc hy
      have h' : (n : ℤ) * y = (p : ℤ) * x := (hZ n y).symm.trans hy
      obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_left ⟨y, h'.symm⟩
      exact ⟨z, (hZ n z).trans hz.symm⟩
    have hZ4 : ∀ (n : ℕ) (u v y : Int), u * (n : ℤ) + v * (p : ℤ) = 1 →
        abNsmul intAbGrp n (u * y) = Int.add y (Int.neg (Int.mul (p : ℤ) (v * y))) := by
      intro n u v y huv
      rw [hZ]
      show (n : ℤ) * (u * y) = y + -((p : ℤ) * (v * y))
      linear_combination y * huv
    have hZ5 : ∀ (n : ℕ) (y : Int), abNsmul intAbGrp n (0 : Int) = Int.add y (Int.neg y) := by
      intro n y
      rw [hZ]
      show (n : ℤ) * 0 = y + -y
      ring
    have hNS : ∀ m : Int, (p : ℤ) * m ≠ 1 := by
      intro m hm
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
      rcases le_or_gt m 0 with h0 | h0 <;> nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn hg
      have hc : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx _
        exact hZ0 n x hn hx
      · intro y hy
        have hy0 := hZ0 n y hn hy
        refine ⟨(0 : Int), hZn0 n, ?_⟩
        show (p : ℤ) * 0 = y
        rw [hy0, mul_zero]
      · rintro x ⟨y, hy⟩
        exact hZ3 n x y hc hy
      · intro y
        obtain ⟨u, v, huv⟩ := hc
        exact ⟨Int.mul v y, Int.mul u y, hZ4 n u v y huv⟩
    · intro h
      obtain ⟨m, hm⟩ := h (1 : Int)
      exact hNS m hm
    · intro n hn hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨m, x⟩ hx hm
        have hx' := (hP n (m, x)).symm.trans hx
        have h2 : Fin.val (abNsmul (zmodAbGrp p hp) n x) = 0 :=
          congrArg (fun z : Int × Fin p => Fin.val (Prod.snd z)) hx'
        have h3 : n * Fin.val x % p = 0 := (hF n x).symm.trans h2
        have hd : p ∣ Fin.val x :=
          Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hg) (Nat.dvd_of_mod_eq_zero h3)
        exact Prod.ext hm (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd (Fin.isLt x)))
      · intro y hy
        have hy0 := hZ0 n y hn hy
        refine ⟨(prodAbGrp intAbGrp (zmodAbGrp p hp)).zero, (NK _).2.1 n, ?_⟩
        show (0 : ℤ) = y
        rw [hy0]
      · rintro ⟨m, x⟩ ⟨k, hk⟩
        obtain ⟨c, hc, hcx⟩ := Nat.exists_mul_mod_eq_of_coprime (Fin.val x) hg (by omega)
        refine ⟨((k : Int), (⟨c, hc⟩ : Fin p)), ?_⟩
        refine (hP n ((k : Int), (⟨c, hc⟩ : Fin p))).trans ?_
        refine Prod.ext hk (Fin.ext ?_)
        exact (hF n ⟨c, hc⟩).trans (hcx.trans (Nat.mod_eq_of_lt (Fin.isLt x)))
      · intro y
        exact ⟨((y : Int), (zmodAbGrp p hp).zero), (0 : Int), hZ5 n y⟩
    · intro h
      have h1 := h ((0 : Int), (⟨1, by omega⟩ : Fin p)) ((0 : Int), (⟨0, by omega⟩ : Fin p)) rfl
      exact Nat.one_ne_zero (congrArg (fun z : Int × Fin p => (Prod.snd z).val) h1)
