import OMAStatements.S_mo_422316
import Mathlib

/-!
Expand the two arguments of the pairing separately. The commutator and
descent both give its alternating part. On the integer lattice the two
coordinate vectors detect the radical and determine every character.
-/

open OMA.S_mo_422316 in
theorem OMA.solution : type_of% @OMA.S_mo_422316.main := by
  have basic {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}
      (h : IsBimult B) :
      (∀ x, B 0 x = 1) ∧ (∀ x, B x 0 = 1) ∧
      (∀ x y, B (-x) y = (B x y)⁻¹) ∧ (∀ x y, B x (-y) = (B x y)⁻¹) := by
    have a (x : V) : B 0 x = 1 := by
      refine mul_right_cancel (show B 0 x * B 0 x = 1 * B 0 x from ?_)
      rw [← h.1, zero_add, one_mul]
    have b (x : V) : B x 0 = 1 := by
      refine mul_right_cancel (show B x 0 * B x 0 = 1 * B x 0 from ?_)
      rw [← h.2, zero_add, one_mul]
    refine ⟨a, b, ?_, ?_⟩
    · intro x y
      apply eq_inv_of_mul_eq_one_left
      rw [← h.1, neg_add_cancel, a]
    · intro x y
      apply eq_inv_of_mul_eq_one_left
      rw [← h.2, neg_add_cancel, b]
  have comm {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}
      (h : IsBimult B) (a b : U) (x y : V) :
      thetaComm B (a,x) (b,y) = (altForm B x y, 0) := by
    obtain ⟨_, _, l, r⟩ := basic h
    apply Prod.ext
    · simp only [thetaComm, thetaMul, thetaInv, altForm, h.1, h.2, l, r]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · change x + y + (-x + -y) = 0
      abel
  have desc {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}
      (h : IsBimult B) (x y v : V) :
      cartierDescent B (fun w => B w y) x y v = altForm B x y := by
    simp only [cartierDescent, altForm, h.1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have symmB {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}
      {Λ : V → Prop} {q : V → U}
      (hq : ∀ i j, Λ i → Λ j → q (i+j) = q i * q j * B j i)
      (i j : V) (hi : Λ i) (hj : Λ j) : B i j = B j i := by
    have e := hq j i hj hi
    rw [add_comm, hq i j hi hj, mul_comm (q j)] at e
    exact (mul_left_cancel e).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ U _ Λ B q h hq
    obtain ⟨a,b,l,r⟩ := basic h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j v hi hj
      unfold ahFactor
      rw [hq i j hi hj, h.2, h.1]
      ac_rfl
    · intro i j hi hj
      exact mul_inv_eq_one.mpr (symmB hq i j hi hj)
    · simp only [IsLattice, inKernelLattice, altForm, mul_inv_eq_one]
      refine ⟨fun i _ => (a i).trans (b i).symm, ?_, ?_⟩
      · intro x y hx hy i hi
        rw [h.1, h.2, hx i hi, hy i hi]
      · intro x hx i hi
        rw [l, r, hx i hi]
    · intro x
      simp only [IsBundleIso, translateFactor, ahFactor, inKernelLattice, altForm,
        mul_inv_eq_one, h.1]
      constructor
      · intro e i hi
        have t := e i 0 hi
        simpa [a, mul_comm] using t.symm
      · intro e i v hi
        rw [e i hi]
        ac_rfl
  · intro V _ U _ Λ B q h hq
    obtain ⟨a,b,l,r⟩ := basic h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, comm h, ?_, ?_, ?_, ?_⟩
    · intro c d x y v
      simp only [thetaMul, h.1, h.2]
      ac_rfl
    · intro g k m
      simp only [thetaMul, h.1, h.2, add_assoc]
      congr 1
      ac_rfl
    · intro g
      simp [thetaMul, a, b]
    · intro g
      simp [thetaMul, thetaInv, l, r, ← mul_assoc]
    · intro i j hi hj
      simp only [thetaMul, hq i j hi hj, symmB hq i j hi hj]
    · intro i c x hi hx
      simp only [thetaMul, mul_inv_eq_one.mp (hx i hi), add_comm i x, mul_comm c (q i)]
    · intro x y i j hx hy hi hj
      simp only [altForm, h.1, h.2, mul_inv_eq_one.mp (hx j hj),
        mul_inv_eq_one.mp (hy i hi), symmB hq i j hi hj]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · intro x y
      simp [altForm]
    · intro x y z
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
    · intro x y z
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
  · intro V _ U _ Λ B h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      constructor
      · intro i v hi
        change B (v+i) y * 1 = B y i * B v y
        rw [h.1, mul_inv_eq_one.mp (hy i hi), mul_one, mul_comm]
      · intro c x v
        rw [comm h]
        simp only [and_self, cartierDescent, altForm, h.1]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
    · intro x z
      simp only [desc h, comm h]
    · intro x
      simp only [desc h, Prod.forall, comm h, Prod.mk.injEq, and_true]
      exact ⟨fun e _ y => e y, fun e => e 1⟩
    · intro n
      simp [IsBimult, h.1, h.2, altForm, mul_pow, inv_pow]
  · intro d
    let L : ℤ × ℤ → Prop := fun v => (d : ℤ) ∣ v.1 ∧ (d : ℤ) ∣ v.2
    have h : IsBimult (stdB d) := by
      constructor
      · intro v w z
        change (((v.1 + w.1) * z.2 : ℤ) : ZMod d) =
          ((v.1 * z.2 : ℤ) : ZMod d) + ((w.1 * z.2 : ℤ) : ZMod d)
        rw [add_mul, Int.cast_add]
      · intro v w z
        change ((v.1 * (w.2 + z.2) : ℤ) : ZMod d) =
          ((v.1 * w.2 : ℤ) : ZMod d) + ((v.1 * z.2 : ℤ) : ZMod d)
        rw [mul_add, Int.cast_add]
    have left (i v : ℤ × ℤ) (hi : L i) : stdB d i v = 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (i.1 * v.2) d).mpr (dvd_mul_of_dvd_left hi.1 _)
    have right (v i : ℤ × ℤ) (hi : L i) : stdB d v i = 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v.1 * i.2) d).mpr (dvd_mul_of_dvd_right hi.2 _)
    have rad (x : ℤ × ℤ) : (∀ y, altForm (stdB d) x y = 1) ↔ L x := by
      constructor
      · intro e
        have a := mul_inv_eq_one.mp (e (0,1))
        have b := mul_inv_eq_one.mp (e (1,0))
        change ((x.1 * 1 : ℤ) : ZMod d) = ((0 * x.2 : ℤ) : ZMod d) at a
        change ((x.1 * 0 : ℤ) : ZMod d) = ((1 * x.2 : ℤ) : ZMod d) at b
        simp only [mul_one, zero_mul, mul_zero, one_mul, Int.cast_zero] at a b
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp a,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp b.symm⟩
      · intro hx y
        exact mul_inv_eq_one.mpr ((left x y hx).trans (right y x hx).symm)
    refine ⟨?_, h, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨dvd_zero _, dvd_zero _⟩, fun _ _ a b =>
        ⟨dvd_add a.1 b.1, dvd_add a.2 b.2⟩, fun _ a =>
        ⟨dvd_neg.mpr a.1, dvd_neg.mpr a.2⟩⟩
    · intro i j _ hj
      rw [left j i hj, one_mul, one_mul]
    · intro x i hi
      exact mul_inv_eq_one.mpr ((right x i hi).trans (left i x hi).symm)
    · intro x
      simp only [desc h]
      exact rad x
    · intro x
      simp only [comm h]
      exact rad x
    · intro χ hχ
      let f : (ℤ × ℤ) →+ ZMod d := AddMonoidHom.mk' (fun y => (χ y).toAdd) hχ
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f (0,1))
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective (f (1,0))
      refine ⟨(a,-b), ?_⟩
      rintro ⟨u,v⟩
      simp only [desc h, comm h, and_self]
      change ((a * v : ℤ) : ZMod d) + -((u * -b : ℤ) : ZMod d) = f (u,v)
      have e : (u,v) = u • ((1,0) : ℤ × ℤ) + v • ((0,1) : ℤ × ℤ) := by
        ext <;> simp
      rw [e, map_add, map_zsmul, map_zsmul, ← ha, ← hb]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_neg]
      ring
