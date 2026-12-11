import OMAStatements.S_mo_176907
import Mathlib

/-!
Every raw abelian group of the statement is turned into a Mathlib `AddCommGroup` (same
operations, so the translation lemmas hold by `rfl`). The chain identities are then
inductions on the formal chains: after unfolding one generator and rewriting with the
bimodule axioms (and commutativity, symmetry, the Leibniz rules where assumed) each step is
a linear identity closed by `module`. The witnesses on `Z[x, y] / (x^2, y^2)` and on
`M_2(Z)` are ring identities in the coordinates plus the general parts applied to the
explicit forms `omegaX`, `etaXY` and the matrix trace.
-/

open OMA.S_mo_176907 in
theorem OMA.solution : type_of% @OMA.S_mo_176907.main := by
  let mk : ∀ G : AbGrp, AddCommGroup G.car := fun G =>
    { add := G.add
      zero := G.zero
      neg := G.neg
      add_assoc := G.add_assoc
      zero_add := G.zero_add
      add_zero := G.add_zero
      add_comm := G.add_comm
      neg_add_cancel := fun x => (G.add_comm _ _).trans (G.add_neg_cancel x)
      sub := fun a b => G.add a (G.neg b)
      sub_eq_add_neg := fun _ _ => rfl
      nsmul := G.nsmul
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := G.zsmul
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  have eadd : ∀ (G : AbGrp) (x y : G.car), G.add x y = x + y := fun _ _ _ => rfl
  have ezero : ∀ G : AbGrp, G.zero = (0 : G.car) := fun _ => rfl
  have ezs : ∀ (G : AbGrp) (k : Int) (x : G.car), G.zsmul k x = k • x := fun _ _ _ => rfl
  have esub : ∀ (G : AbGrp) (x y : G.car), G.sub x y = x - y := fun _ _ _ => rfl
  have P1 : part1_complex_and_hh0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro A M d
      induction d with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨k, m, a, b⟩ := hd
        simp only [b2, b1, ih, M.rsmul_mul, M.lsmul_mul, M.bimod_assoc, eadd, ezero, ezs, esub]
        module
    · intro A M e N f
      induction e with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨k, m, a, b, c⟩ := hd
        simp only [b3, b2, eval1, ih, M.rsmul_mul, M.lsmul_mul, M.bimod_assoc, A.mul_assoc,
          eadd, ezero, ezs]
        module
    · intro A M N phi hadd
      have hadd' : ∀ x y : M.ab.car, phi (x + y) = phi x + phi y := hadd
      let F : M.ab.car →+ N.car := AddMonoidHom.mk' phi hadd'
      have hF : ∀ x, F x = phi x := fun _ => rfl
      constructor
      · intro h
        refine ⟨hadd, fun m a => ?_⟩
        have h1 := h [(1, m, a)]
        have h2 : F ((1 : Int) • (M.rsmul m a - M.lsmul a m) + 0) = 0 := h1
        rw [map_add, map_zsmul, map_sub, map_zero, one_smul, add_zero, sub_eq_zero] at h2
        exact h2
      · rintro ⟨-, htr⟩ c
        induction c with
        | nil => exact map_zero F
        | cons hd tl ih =>
          obtain ⟨k, m, a⟩ := hd
          have e : F (k • (M.rsmul m a - M.lsmul a m) + b1 tl) = 0 := by
            rw [map_add, map_zsmul, map_sub, hF, hF, hF, htr, ih, sub_self, smul_zero, ezero,
              add_zero]
          exact e
  have P2 : part2_hh1_hh2_hkr := by
    intro A M hc hs
    have hc' : ∀ a b : A.ab.car, A.mul a b = A.mul b a := hc
    have hs' : ∀ (a : A.ab.car) (m : M.ab.car), M.lsmul a m = M.rsmul m a := hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      induction c with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨k, m, a⟩ := hd
        simp only [b1, ih, hs', eadd, ezero, ezs, esub]
        module
    · intro N omega hbi
      constructor
      · intro h
        refine ⟨hbi, fun m a b => ?_⟩
        have h1 := h [(1, m, a, b)]
        have h2 : (1 : Int) • omega (M.rsmul m a) b +
            ((-1 : Int) • omega m (A.mul a b) + ((1 : Int) • omega (M.lsmul b m) a + 0)) = 0 := h1
        rw [hs', one_smul, one_smul, neg_one_smul, add_zero] at h2
        show omega m (A.mul a b) = omega (M.rsmul m a) b + omega (M.rsmul m b) a
        calc omega m (A.mul a b)
            = omega m (A.mul a b) + (omega (M.rsmul m a) b +
                (-omega m (A.mul a b) + omega (M.rsmul m b) a)) := by rw [h2, add_zero]
          _ = omega (M.rsmul m a) b + omega (M.rsmul m b) a := by abel
      · rintro ⟨-, hL⟩ d
        induction d with
        | nil => rfl
        | cons hd tl ih =>
          obtain ⟨k, m, a, b⟩ := hd
          simp only [b2, eval1, ih, hL, hs', eadd, ezero, ezs]
          module
    · intro N eta hK e
      obtain ⟨-, -, hL1, hL2⟩ := hK
      induction e with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨k, m, a, b, c⟩ := hd
        simp only [b3, eval2, ih, hL1, hL2, hs', eadd, ezero, ezs]
        module
    · intro m a b
      constructor
      · intro N f _
        simp only [sh2, b2, eval1, hc' b a, hs', eadd, ezero, ezs]
        module
      · intro N eta hK
        obtain ⟨⟨-, t2, t3⟩, halt, -, -⟩ := hK
        have hanti : eta m a b + eta m b a = 0 := by
          have h := halt m (A.ab.add a b)
          rw [t2, t3, t3, halt, halt] at h
          simp only [eadd, ezero] at h
          rw [zero_add, add_zero] at h
          exact h
        have h5 : eta m b a = -(eta m a b) := eq_neg_of_add_eq_zero_right hanti
        simp only [sh2, eval2, eadd, ezero, ezs]
        rw [h5]
        module
  have P1c := P1.2.2
  have hcP : poly2Alg.IsComm := by
    intro (a : Poly2) (b : Poly2)
    show (⟨a.a * b.a, a.a * b.b + a.b * b.a, a.a * b.c + a.c * b.a,
        a.a * b.d + a.b * b.c + a.c * b.b + a.d * b.a⟩ : Poly2) =
      ⟨b.a * a.a, b.a * a.b + b.b * a.a, b.a * a.c + b.c * a.a,
        b.a * a.d + b.b * a.c + b.c * a.b + b.d * a.a⟩
    simp only [Poly2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hsP : (regularBimod poly2Alg).IsSym := fun a m => hcP a m
  have hK1 : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
    refine ⟨⟨fun (m1 m2 a : Poly2) => ?_, fun (m a1 a2 : Poly2) => ?_⟩,
      fun (m a b : Poly2) => ?_⟩
    · show (m1.a + m2.a) * a.b = m1.a * a.b + m2.a * a.b
      ring
    · show m.a * (a1.b + a2.b) = m.a * a1.b + m.a * a2.b
      ring
    · show m.a * (a.a * b.b + a.b * b.a) = (m.a * a.a) * b.b + (m.a * b.a) * a.b
      ring
  have hb1 : b1 (A := poly2Alg) (M := regularBimod poly2Alg) [(1, poly2Alg.one, polyX)] =
      poly2Alg.ab.zero := rfl
  have hnB1 : ¬ InB1 (A := poly2Alg) (M := regularBimod poly2Alg)
      [(1, poly2Alg.one, polyX)] := by
    rintro ⟨d, hd⟩
    have h := hd intAbGrp omegaX hK1.1
    have h0 := ((P2 poly2Alg (regularBimod poly2Alg) hcP hsP).2.1 intAbGrp omegaX hK1.1).2 hK1 d
    have h' : (1 : Int) = 0 := h.trans h0
    omega
  have hK2 : IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
    refine ⟨⟨fun (m1 m2 a b : Poly2) => ?_, fun (m a1 a2 b : Poly2) => ?_,
      fun (m a u v : Poly2) => ?_⟩, fun (m a : Poly2) => ?_, fun (m a b c : Poly2) => ?_,
      fun (m a b c : Poly2) => ?_⟩
    · show (m1.a + m2.a) * (a.b * b.c - a.c * b.b) =
        m1.a * (a.b * b.c - a.c * b.b) + m2.a * (a.b * b.c - a.c * b.b)
      ring
    · show m.a * ((a1.b + a2.b) * b.c - (a1.c + a2.c) * b.b) =
        m.a * (a1.b * b.c - a1.c * b.b) + m.a * (a2.b * b.c - a2.c * b.b)
      ring
    · show m.a * (a.b * (u.c + v.c) - a.c * (u.b + v.b)) =
        m.a * (a.b * u.c - a.c * u.b) + m.a * (a.b * v.c - a.c * v.b)
      ring
    · show m.a * (a.b * a.c - a.c * a.b) = 0
      ring
    · show m.a * ((a.a * b.b + a.b * b.a) * c.c - (a.a * b.c + a.c * b.a) * c.b) =
        (m.a * a.a) * (b.b * c.c - b.c * c.b) + (m.a * b.a) * (a.b * c.c - a.c * c.b)
      ring
    · show m.a * (a.b * (b.a * c.c + b.c * c.a) - a.c * (b.a * c.b + b.b * c.a)) =
        (m.a * b.a) * (a.b * c.c - a.c * c.b) + (m.a * c.a) * (a.b * b.c - a.c * b.b)
      ring
  have hZ2 : InZ2 (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) :=
    ((P2 poly2Alg (regularBimod poly2Alg) hcP hsP).2.2.2 poly2Alg.one polyX polyY).1
  have hev2 : eval2 (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY
      (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) = (2 : Int) :=
    rfl
  have hnB2 : ¬ InB2 (A := poly2Alg) (M := regularBimod poly2Alg)
      (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) := by
    rintro ⟨e, he⟩
    have h := he intAbGrp etaXY hK2.1
    have h0 := (P2 poly2Alg (regularBimod poly2Alg) hcP hsP).2.2.1 intAbGrp etaXY hK2 e
    have h' : (2 : Int) = 0 := hev2.symm.trans (h.trans h0)
    omega
  have hncomm : ¬ mat2Alg.IsComm := by
    intro h
    have h1 := h matE12 matE21
    have h2 : (1 : Int) = 0 := congrArg Mat2.m11 h1
    omega
  have hb1m : b1 (A := mat2Alg) (M := regularBimod mat2Alg) [(1, matE12, matE21)] ≠
      mat2Alg.ab.zero := by
    intro h
    have h2 : (1 : Int) = 0 := congrArg Mat2.m11 h
    omega
  have hTr : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
    refine ⟨fun (x y : Mat2) => ?_, fun (m a : Mat2) => ?_⟩
    · show (x.m11 + y.m11) + (x.m22 + y.m22) = (x.m11 + x.m22) + (y.m11 + y.m22)
      ring
    · show (m.m11 * a.m11 + m.m12 * a.m21) + (m.m21 * a.m12 + m.m22 * a.m22) =
        (a.m11 * m.m11 + a.m12 * m.m21) + (a.m21 * m.m12 + a.m22 * m.m22)
      ring
  have hlast : ∀ c : C1 mat2Alg (regularBimod mat2Alg), b1 c ≠ mat2Alg.one := by
    intro c h
    have ht := ((P1c mat2Alg (regularBimod mat2Alg) intAbGrp matTrace hTr.1).2 hTr) c
    rw [h] at ht
    have h2 : (2 : Int) = 0 := ht
    omega
  have P3 : part3_witnesses :=
    ⟨hcP, hsP, hK1, hb1, hnB1, hK2, hZ2, hev2, hnB2, hncomm, hb1m, hTr, hlast⟩
  exact ⟨P1, P2, P3⟩
