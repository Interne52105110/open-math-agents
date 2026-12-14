import OMAStatements.S_mo_407134
import Mathlib

/-!
The residue of the logarithmic differential is additive on products.
Apply this to local factorizations and sum over the given support.
On the projective line only the coefficient of degree minus one matters.
-/

open OMA.S_mo_407134 in
theorem OMA.solution : type_of% @OMA.S_mo_407134.main := by
  have deg : ∀ (k : FieldData) (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
      fieldIntCast k (lineBundleDeg L) = k.zero := by
    intro k X L
    let _ : Add k.Carrier := ⟨k.add⟩
    let _ : Mul k.Carrier := ⟨k.mul⟩
    let _ : Zero k.Carrier := ⟨k.zero⟩
    let _ : One k.Carrier := ⟨k.one⟩
    let _ : Neg k.Carrier := ⟨k.neg⟩
    let _ : CommRing k.Carrier := CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.neg_add
      k.mul_assoc k.mul_comm k.one_mul k.left_distrib
    have nc (n : ℕ) : fieldNatCast k n = (n : k.Carrier) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [fieldNatCast, ih, Nat.cast_succ]
        rfl
    have ic (n : ℤ) : fieldIntCast k n = (n : k.Carrier) := by
      cases n with
      | ofNat n => rw [fieldIntCast, nc, show Int.ofNat n = (n : ℤ) from rfl, Int.cast_natCast]
      | negSucc n =>
        rw [fieldIntCast, nc, Int.cast_negSucc]
        rfl
    let _ : Add X.K.Carrier := ⟨X.K.add⟩
    let _ : Mul X.K.Carrier := ⟨X.K.mul⟩
    let _ : Zero X.K.Carrier := ⟨X.K.zero⟩
    let _ : One X.K.Carrier := ⟨X.K.one⟩
    let _ : Neg X.K.Carrier := ⟨X.K.neg⟩
    let _ : CommRing X.K.Carrier := CommRing.ofMinimalAxioms X.K.add_assoc X.K.zero_add
      X.K.neg_add X.K.mul_assoc X.K.mul_comm X.K.one_mul X.K.left_distrib
    have one : (1 : X.K.Carrier) ≠ 0 := X.K.one_ne_zero
    have inv (a : X.K.Carrier) (ha : a ≠ 0) : a * X.K.inv a = 1 := X.K.mul_inv a ha
    have nz (a b : X.K.Carrier) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
      intro h
      apply hb
      calc
        b = a * X.K.inv a * b := by rw [inv a ha, one_mul]
        _ = a * b * X.K.inv a := mul_right_comm _ _ _
        _ = 0 := by rw [h, zero_mul]
    have loc (P : X.Point) : X.res P L.connForm =
        ((L.order P : k.Carrier) * (X.ptDeg P : k.Carrier)) := by
      let R := fun a => X.res P (X.smul (X.K.inv a) (X.d a))
      have rone : R 1 = 0 := by
        change X.res P (X.smul (X.K.inv X.K.one) (X.d X.K.one)) = 0
        rw [X.d_one]
        have e := X.smul_add (X.K.inv X.K.one) X.Ωzero X.Ωzero
        rw [X.Ωzero_add] at e
        have t := congrArg (X.res P) e
        rw [X.res_add] at t
        exact left_eq_add.mp t
      have prod (a b : X.K.Carrier) (ha : a ≠ 0) (hb : b ≠ 0) :
          R (a * b) = R a + R b := by
        have cancel (x y : X.K.Carrier) (hx : x ≠ 0) (hy : y ≠ 0) :
            X.K.mul (X.K.inv (X.K.mul x y)) x = X.K.inv y := by
          change X.K.inv (x * y) * x = X.K.inv y
          calc
            _ = X.K.inv (x * y) * x * (y * X.K.inv y) := by rw [inv y hy, mul_one]
            _ = (x * y * X.K.inv (x * y)) * X.K.inv y := by ring
            _ = _ := by rw [inv _ (nz x y hx hy), one_mul]
        change R (X.K.mul a b) = _
        unfold R
        rw [X.d_mul, X.smul_add, ← X.smul_mul, ← X.smul_mul, cancel a b ha hb,
          X.K.mul_comm a b, cancel b a hb ha, X.res_add]
        exact add_comm _ _
      let t := X.uniformizer P
      have ht : t ≠ 0 := X.uniformizer_ne_zero P
      have power (n : ℕ) : fieldNatPow X.K t n ≠ 0 ∧
          R (fieldNatPow X.K t n) = (n : k.Carrier) * (X.ptDeg P : k.Carrier) := by
        induction n with
        | zero => exact ⟨one, by rw [Nat.cast_zero, zero_mul]; exact rone⟩
        | succ n ih =>
          rw [fieldNatPow]
          refine ⟨nz _ _ ht ih.1, ?_⟩
          have rt : R t = (X.ptDeg P : k.Carrier) :=
            (X.res_dlog_uniformizer P).trans (nc _)
          exact (prod _ _ ht ih.1).trans (by rw [rt, ih.2, Nat.cast_succ, add_mul, one_mul, add_comm])
      have zp (m : ℤ) : fieldZPow X.K t m ≠ 0 ∧
          R (fieldZPow X.K t m) = (m : k.Carrier) * (X.ptDeg P : k.Carrier) := by
        cases m with
        | ofNat n => rw [show Int.ofNat n = (n : ℤ) from rfl, Int.cast_natCast]; exact power n
        | negSucc n =>
          let a := fieldNatPow X.K t (n+1)
          have ha : a ≠ 0 := (power _).1
          have hi : X.K.inv a ≠ 0 := by
            intro e
            exact one ((inv a ha).symm.trans (by rw [e, mul_zero]))
          refine ⟨hi, ?_⟩
          have e := prod a _ ha hi
          rw [inv a ha, rone, show R a = _ from (power (n+1)).2] at e
          rw [Int.cast_negSucc, neg_mul]
          exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)
      obtain ⟨u, η, hu, hη, eq⟩ := L.local_regular P
      rw [← eq, X.res_add, X.res_regular P η hη]
      change R (u * fieldZPow X.K t (L.order P)) + 0 = _
      rw [prod _ _ (X.localUnit_ne_zero P u hu) (zp _).1, (zp _).2,
        show R u = 0 from X.res_regular P _ (X.regular_dlog_unit P u hu), zero_add, add_zero]
    have sum (S : List X.Point) :
        ((intListSum (S.map fun P => L.order P * (X.ptDeg P : ℤ))) : k.Carrier) =
          fieldListSum k (S.map (X.res · L.connForm)) := by
      induction S with
      | nil => rfl
      | cons P S ih =>
        rw [List.map_cons, intListSum, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih,
          List.map_cons, fieldListSum, loc]
        rfl
    rw [ic, lineBundleDeg, sum]
    apply X.residue_theorem _ _ L.support_nodup
    intro P hP
    rw [loc, L.order_zero_outside P hP, Int.cast_zero, zero_mul]
    rfl
  have p1 (k : FieldData) (m : ℤ) : hasP1Connection k m ↔ fieldIntCast k m = k.zero := by
    constructor
    · rintro ⟨f, g, h⟩
      exact (h (.negSucc 0)).symm
    · intro h
      refine ⟨[], [], ?_⟩
      have hn : k.neg k.zero = k.zero := by
        simpa only [k.add_comm (k.neg k.zero), k.zero_add] using k.neg_add k.zero
      rintro (_ | (_ | j))
      · rfl
      · exact h.symm
      · exact hn
  refine ⟨deg, fun k h X L => h _ (deg k X L),
    fun k p h X L => (h.2 _).mp (deg k X L), p1, ?_, ?_⟩
  · intro k p h
    exact ⟨by have := h.1; omega, (p1 _ _).mpr ((h.2 _).mpr (dvd_refl _))⟩
  · intro p hp d h
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h d.natAbs)
      (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self hp)
