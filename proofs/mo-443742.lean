import OMAStatements.S_mo_443742
import Mathlib

/-!
Every part is proved directly. The key general fact is that saturating an open set of cocycles
by coboundaries gives an open set (translations are continuous), so the quotient map to
cohomology is open; from this, Hausdorff cohomology is equivalent to closed coboundaries, the
Kunneth cross product is continuous, and homotopy equivalences give homeomorphisms. The 2-adic
examples are checked by hand: 3Z is dense (1 - 4^k is a multiple of 3 that is 2-adically close
to 1), while 2Z is open and closed.
-/

open OMA.S_mo_443742 in
theorem OMA.solution : type_of% @OMA.S_mo_443742.main := by
  have openOfLocal : ∀ {X : Type} (t : TopSpace X) (A : X → Prop),
      (∀ x, A x → ∃ U : X → Prop, t.IsOpen U ∧ U x ∧ ∀ y, U y → A y) → t.IsOpen A := by
    intro X t A h
    have hEq : A = (fun x => ∃ U, (t.IsOpen U ∧ ∀ y, U y → A y) ∧ U x) := by
      funext x
      apply propext
      constructor
      · intro hx
        obtain ⟨U, hU, hUx, hUA⟩ := h x hx
        exact ⟨U, ⟨hU, hUA⟩, hUx⟩
      · rintro ⟨U, ⟨_, hUA⟩, hUx⟩
        exact hUA x hUx
    rw [hEq]
    exact t.isOpen_sUnion _ (fun U hU => hU.1)
  have gAddZero : ∀ (G : TopAbGroup) (x : G.Carrier), G.add x G.zero = x := by
    intro G x
    rw [G.add_comm, G.zero_add]
  have gAddNeg : ∀ (G : TopAbGroup) (x : G.Carrier), G.add x (G.neg x) = G.zero := by
    intro G x
    rw [G.add_comm, G.add_left_neg]
  have gNegZero : ∀ (G : TopAbGroup), G.neg G.zero = G.zero := by
    intro G
    have h := G.add_left_neg G.zero
    rw [gAddZero] at h
    exact h
  have gSubZero : ∀ (G : TopAbGroup) (x : G.Carrier), G.sub x G.zero = x := by
    intro G x
    unfold OMA.S_mo_443742.TopAbGroup.sub
    rw [gNegZero, gAddZero]
  have gAddSub : ∀ (G : TopAbGroup) (x z : G.Carrier), G.add x (G.sub z x) = z := by
    intro G x z
    unfold OMA.S_mo_443742.TopAbGroup.sub
    rw [G.add_comm z, ← G.add_assoc, gAddNeg, G.zero_add]
  have gSubAddLeft : ∀ (G : TopAbGroup) (x b : G.Carrier), G.sub (G.add x b) x = b := by
    intro G x b
    unfold OMA.S_mo_443742.TopAbGroup.sub
    rw [G.add_comm x b, G.add_assoc, gAddNeg, gAddZero]
  have cobCoc : ∀ (C : TopCochainComplex) (n : Nat) (b : (C.obj n).Carrier),
      IsCoboundary C n b → C.d n b = (C.obj (n + 1)).zero := by
    intro C n b hb
    cases n with
    | zero =>
      have hb' : b = (C.obj 0).zero := hb
      rw [hb', C.d_zero]
    | succ k =>
      obtain ⟨y, rfl⟩ := hb
      exact C.d_comp k y
  have subCoc : ∀ (C : TopCochainComplex) (n : Nat) (a b : Cocycle C n),
      C.d n ((C.obj n).sub a.val b.val) = (C.obj (n + 1)).zero := by
    intro C n a b
    unfold OMA.S_mo_443742.TopAbGroup.sub
    rw [C.d_add, C.d_neg, a.property, b.property, gNegZero, gAddZero]
  have transl : ∀ (G : TopAbGroup) (b : G.Carrier) (V : G.Carrier → Prop),
      G.top.IsOpen V → G.top.IsOpen (fun y => V (G.add y b)) := by
    intro G b V hV
    apply openOfLocal
    intro y hy
    obtain ⟨U1, U2, hU1, _, hy1, hb2, hsub⟩ := G.cont_add V hV (y, b) hy
    exact ⟨U1, hU1, hy1, fun y' hy' => hsub (y', b) hy' hb2⟩
  have satOpen : ∀ (C : TopCochainComplex) (n : Nat) (V : (C.obj n).Carrier → Prop),
      (C.obj n).top.IsOpen V →
      (cohomTop C n).IsOpen
        (fun h => ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = h ∧ V z.val) := by
    intro C n V hV
    refine ⟨fun y => ∃ b, IsCoboundary C n b ∧ V ((C.obj n).add y b), ?_, ?_⟩
    · apply openOfLocal
      rintro y ⟨b, hb, hVb⟩
      exact ⟨fun y' => V ((C.obj n).add y' b), transl _ b V hV, hVb, fun y' h => ⟨b, hb, h⟩⟩
    · intro x
      constructor
      · rintro ⟨z, hz, hVz⟩
        have hr : IsCoboundary C n ((C.obj n).sub z.val x.val) := Quotient.exact hz
        refine ⟨(C.obj n).sub z.val x.val, hr, ?_⟩
        rw [gAddSub]
        exact hVz
      · rintro ⟨b, hb, hVb⟩
        refine ⟨⟨(C.obj n).add x.val b, ?_⟩, ?_, hVb⟩
        · rw [C.d_add, x.property, cobCoc C n b hb, gAddZero]
        · apply Quotient.sound
          show IsCoboundary C n ((C.obj n).sub ((C.obj n).add x.val b) x.val)
          rw [gSubAddLeft]
          exact hb
  have hausIff : ∀ (C : TopCochainComplex) (n : Nat),
      OMA.S_mo_443742.IsHausdorff (cohomTop C n) ↔
        OMA.S_mo_443742.IsClosed (cocycleTop C n) (coboundarySub C n) := by
    intro C n
    constructor
    · intro hH
      show (cocycleTop C n).IsOpen (fun z => ¬ coboundarySub C n z)
      apply openOfLocal
      intro z hz
      have hne : Quotient.mk (cohomSetoid C n) z ≠
          Quotient.mk (cohomSetoid C n) ⟨(C.obj n).zero, C.d_zero n⟩ := by
        intro heq
        have hr : IsCoboundary C n ((C.obj n).sub z.val (C.obj n).zero) := Quotient.exact heq
        rw [gSubZero] at hr
        exact hz hr
      obtain ⟨U, V, hU, _, hUz, hV0, hdisj⟩ := hH _ _ hne
      refine ⟨fun w => U (Quotient.mk (cohomSetoid C n) w), hU, hUz, ?_⟩
      intro w hw hcob
      apply hdisj (Quotient.mk (cohomSetoid C n) w)
      refine ⟨hw, ?_⟩
      have heq : Quotient.mk (cohomSetoid C n) w =
          Quotient.mk (cohomSetoid C n) ⟨(C.obj n).zero, C.d_zero n⟩ := by
        apply Quotient.sound
        show IsCoboundary C n ((C.obj n).sub w.val (C.obj n).zero)
        rw [gSubZero]
        exact hcob
      rw [heq]
      exact hV0
    · intro hcl x y hxy
      obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := cohomSetoid C n) x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := cohomSetoid C n) y
      have hnr : ¬ IsCoboundary C n ((C.obj n).sub a.val b.val) :=
        fun h => hxy (Quotient.sound h)
      obtain ⟨W0, hW0, hiff⟩ := hcl
      have hc : W0 ((C.obj n).sub a.val b.val) := (hiff ⟨_, subCoc C n a b⟩).1 hnr
      obtain ⟨U1, U2, hU1, hU2, ha1, hb2, hsub⟩ :=
        (C.obj n).cont_add W0 hW0 (a.val, (C.obj n).neg b.val) hc
      refine ⟨fun h => ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = h ∧ U1 z.val,
        fun h => ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = h ∧
          U2 ((C.obj n).neg z.val),
        satOpen C n U1 hU1,
        satOpen C n (fun v => U2 ((C.obj n).neg v)) ((C.obj n).cont_neg U2 hU2),
        ⟨a, rfl, ha1⟩, ⟨b, rfl, hb2⟩, ?_⟩
      intro h hh
      obtain ⟨⟨z1, hz1, h1⟩, ⟨z2, hz2, h2⟩⟩ := hh
      have hW : W0 ((C.obj n).sub z1.val z2.val) := hsub (z1.val, (C.obj n).neg z2.val) h1 h2
      have hcob : IsCoboundary C n ((C.obj n).sub z1.val z2.val) :=
        Quotient.exact (hz1.trans hz2.symm)
      exact (hiff ⟨_, subCoc C n z1 z2⟩).2 hW hcob
  have contMap : ∀ (C D : TopCochainComplex) (F : TopCochainMap C D) (n : Nat),
      OMA.S_mo_443742.Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n) := by
    intro C D F n U hU
    obtain ⟨V, hV, hiff⟩ := hU
    exact ⟨fun x => V (F.f n x), F.map_cont n V hV,
      fun z => hiff ⟨F.f n z.val, by rw [F.comm_d, z.property, F.map_zero]⟩⟩
  have injHaus : ∀ (X Y : Type) (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y),
      OMA.S_mo_443742.Continuous tX tY f → (∀ x1 x2, f x1 = f x2 → x1 = x2) →
      OMA.S_mo_443742.IsHausdorff tY → OMA.S_mo_443742.IsHausdorff tX := by
    intro X Y tX tY f hf hinj hY x y hxy
    obtain ⟨U, V, hU, hV, hUx, hVy, hdisj⟩ := hY (f x) (f y) (fun h => hxy (hinj x y h))
    exact ⟨fun z => U (f z), fun z => V (f z), hf U hU, hf V hV, hUx, hVy, fun z => hdisj (f z)⟩
  have homLeft : ∀ (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat)
      (x : (C.obj n).Carrier), C.d n x = (C.obj (n + 1)).zero →
      IsCoboundary C n ((C.obj n).sub (E.invFun.f n (E.toFun.f n x)) x) := by
    intro C D E n x hx
    cases n with
    | zero =>
      show (C.obj 0).sub (E.invFun.f 0 (E.toFun.f 0 x)) x = (C.obj 0).zero
      rw [E.left_homotopy_zero, hx, E.hLeft_zero]
    | succ k =>
      refine ⟨E.hLeft k x, ?_⟩
      rw [E.left_homotopy_succ, hx, E.hLeft_zero, gAddZero]
  have homRight : ∀ (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat)
      (y : (D.obj n).Carrier), D.d n y = (D.obj (n + 1)).zero →
      IsCoboundary D n ((D.obj n).sub (E.toFun.f n (E.invFun.f n y)) y) := by
    intro C D E n y hy
    cases n with
    | zero =>
      show (D.obj 0).sub (E.toFun.f 0 (E.invFun.f 0 y)) y = (D.obj 0).zero
      rw [E.right_homotopy_zero, hy, E.hRight_zero]
    | succ k =>
      refine ⟨E.hRight k y, ?_⟩
      rw [E.right_homotopy_succ, hy, E.hRight_zero, gAddZero]
  have hEquivPart : ∀ (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat),
      (∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
      (∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
      (OMA.S_mo_443742.IsHausdorff (cohomTop C n) ↔
        OMA.S_mo_443742.IsHausdorff (cohomTop D n)) := by
    intro C D E n
    have h1 : ∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x := by
      intro x
      obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := cohomSetoid C n) x
      apply Quotient.sound
      exact homLeft C D E n a.val a.property
    have h2 : ∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y := by
      intro y
      obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := cohomSetoid D n) y
      apply Quotient.sound
      exact homRight C D E n b.val b.property
    refine ⟨h1, h2, ⟨fun hC => ?_, fun hD => ?_⟩⟩
    · exact injHaus _ _ _ _ (cohomMap E.invFun n) (contMap D C E.invFun n)
        (fun y1 y2 h => by rw [← h2 y1, ← h2 y2, h]) hC
    · exact injHaus _ _ _ _ (cohomMap E.toFun n) (contMap C D E.toFun n)
        (fun x1 x2 h => by rw [← h1 x1, ← h1 x2, h]) hD
  have kunnethCont : ∀ (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : Nat),
      OMA.S_mo_443742.Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p + q))
        (kunnethCross P p q) := by
    intro A B T P p q U hU pr hpr
    obtain ⟨V, hV, hiff⟩ := hU
    obtain ⟨x, y⟩ := pr
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := cohomSetoid A p) x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := cohomSetoid B q) y
    have hVab : V (P.mu p q a.val b.val) := (hiff _).1 hpr
    obtain ⟨U1, U2, hU1, hU2, ha1, hb2, hsub⟩ := P.mu_cont p q V hV (a.val, b.val) hVab
    refine ⟨fun h => ∃ z : Cocycle A p, Quotient.mk (cohomSetoid A p) z = h ∧ U1 z.val,
      fun h => ∃ z : Cocycle B q, Quotient.mk (cohomSetoid B q) z = h ∧ U2 z.val,
      satOpen A p U1 hU1, satOpen B q U2 hU2, ⟨a, rfl, ha1⟩, ⟨b, rfl, hb2⟩, ?_⟩
    intro qq hq1 hq2
    obtain ⟨z1, hz1e, hz1⟩ := hq1
    obtain ⟨z2, hz2e, hz2⟩ := hq2
    have hqq : qq = (Quotient.mk (cohomSetoid A p) z1, Quotient.mk (cohomSetoid B q) z2) :=
      Prod.ext hz1e.symm hz2e.symm
    rw [hqq]
    exact (hiff _).2 (hsub (z1.val, z2.val) hz1 hz2)
  have zeroDiff : ∀ (C M : TopCochainComplex), ContChainHomotopyEquiv C M → ∀ (n : Nat),
      (∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero) →
      OMA.S_mo_443742.IsHausdorff (M.obj n).top →
      OMA.S_mo_443742.IsHausdorff (cohomTop C n) ∧
        OMA.S_mo_443742.IsClosed (cocycleTop C n) (coboundarySub C n) := by
    intro C M E n hd hM
    have cobIff : ∀ (k : Nat) (x : (M.obj k).Carrier),
        IsCoboundary M k x ↔ x = (M.obj k).zero := by
      intro k x
      cases k with
      | zero => exact Iff.rfl
      | succ j =>
        constructor
        · rintro ⟨y, rfl⟩
          exact hd j y
        · intro hx
          exact ⟨(M.obj j).zero, (hd j _).trans hx.symm⟩
    have hHM : OMA.S_mo_443742.IsHausdorff (cohomTop M n) := by
      apply (hausIff M n).2
      refine ⟨fun x => x ≠ (M.obj n).zero, ?_, fun z => not_congr (cobIff n z.val)⟩
      apply openOfLocal
      intro x hx
      obtain ⟨U, V, hU, _, hUx, hV0, hdisj⟩ := hM x (M.obj n).zero hx
      refine ⟨U, hU, hUx, fun y hy hy0 => hdisj y ⟨hy, ?_⟩⟩
      rw [hy0]
      exact hV0
    have hC : OMA.S_mo_443742.IsHausdorff (cohomTop C n) := ((hEquivPart C M E n).2.2).2 hHM
    exact ⟨hC, (hausIff C n).1 hC⟩
  have discHaus : ∀ X : Type, OMA.S_mo_443742.IsHausdorff (discreteTop X) := by
    intro X x y hxy
    exact ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
      fun z hz => hxy (hz.1.symm.trans hz.2)⟩
  have ballOpen : ∀ (k : Nat) (x : Int),
      twoAdicTop.IsOpen (fun z => ((2 ^ k : Nat) : Int) ∣ z - x) := by
    intro k x z hz
    refine ⟨k, fun y hy => ?_⟩
    show ((2 ^ k : Nat) : Int) ∣ y - x
    have e : y - x = (y - z) + (z - x) := by ring
    rw [e]
    exact dvd_add hy hz
  have hlt : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  have twoAdicHaus : OMA.S_mo_443742.IsHausdorff twoAdicTop := by
    intro x y hxy
    refine ⟨fun z => ((2 ^ (x - y).natAbs : Nat) : Int) ∣ z - x,
      fun z => ((2 ^ (x - y).natAbs : Nat) : Int) ∣ z - y,
      ballOpen _ x, ballOpen _ y, by simp, by simp, ?_⟩
    rintro z ⟨h1, h2⟩
    have h3 : ((2 ^ (x - y).natAbs : Nat) : Int) ∣ x - y := by
      have h6 := dvd_sub h2 h1
      have e : (z - y) - (z - x) = x - y := by ring
      rw [e] at h6
      exact h6
    have h4 : (x - y).natAbs < ((2 ^ (x - y).natAbs : Nat) : Int).natAbs := by
      rw [Int.natAbs_natCast]
      exact hlt _
    have h5 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 h4
    exact hxy (by omega)
  have p3a : ∀ n : Nat, OMA.S_mo_443742.IsHausdorff (twoAdicComplex3.obj n).top := by
    intro n
    match n with
    | 0 => exact discHaus Int
    | 1 => exact twoAdicHaus
    | _ + 2 => exact discHaus Unit
  have p3b : OMA.S_mo_443742.IsHausdorff (cohomTop discComplex3 1) :=
    (hausIff discComplex3 1).2 ⟨fun x => ¬ IsCoboundary discComplex3 1 x, trivial, fun _ => Iff.rfl⟩
  have p3c : OMA.S_mo_443742.IsHausdorff (cohomTop unitDiscComplex 0) :=
    (hausIff unitDiscComplex 0).2
      ⟨fun x => ¬ IsCoboundary unitDiscComplex 0 x, trivial, fun _ => Iff.rfl⟩
  have p3d : OMA.S_mo_443742.Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
      (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) := by
    intro U _
    exact ⟨fun x => U (kunnethCross (mulKunnethPairing 3) 1 0
      (Quotient.mk (cohomSetoid discComplex3 1) ⟨x, rfl⟩, unitClass)), trivial, fun _ => Iff.rfl⟩
  have k1 : ∀ u v w : Int, (3 : Int) * w = u * 1 + -(v * 1) → (3 : Int) * w = u + -v := by
    intro u v w h
    rw [h]
    ring
  have p3e : ∀ a1 a2 : Cohom discComplex3 1,
      kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
        kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2 := by
    intro a1 a2 h
    obtain ⟨z1, rfl⟩ := Quotient.exists_rep (s := cohomSetoid discComplex3 1) a1
    obtain ⟨z2, rfl⟩ := Quotient.exists_rep (s := cohomSetoid discComplex3 1) a2
    obtain ⟨w, hw⟩ := Quotient.exact h
    apply Quotient.sound
    exact ⟨w, k1 z1.val z2.val w hw⟩
  have k2 : ∀ u : Int, (3 : Int) * 0 = u * 1 + -u := by
    intro u
    ring
  have p3f : ∀ y : Cohom twoAdicComplex3 1, ∃ a : Cohom discComplex3 1,
      kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y := by
    intro y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep (s := cohomSetoid twoAdicComplex3 1) y
    refine ⟨Quotient.mk (cohomSetoid discComplex3 1) ⟨z.val, rfl⟩, ?_⟩
    apply Quotient.sound
    exact ⟨(0 : Int), k2 z.val⟩
  have p3h : ¬ OMA.S_mo_443742.IsClosed (cocycleTop twoAdicComplex3 1)
      (coboundarySub twoAdicComplex3 1) := by
    rintro ⟨W, hW, hiff⟩
    have h1 : W (1 : Int) := by
      apply (hiff ⟨(1 : Int), rfl⟩).1
      rintro ⟨(w : Int), hw⟩
      have hw' : (3 : Int) * w = 1 := hw
      omega
    obtain ⟨k, hk⟩ := hW (1 : Int) h1
    have hdvd2 : ((2 ^ k : Nat) : Int) ∣ ((1 : Int) - 4 ^ k) - 1 := by
      have h24 : (2 : Int) ^ k ∣ (4 : Int) ^ k := pow_dvd_pow_of_dvd (by norm_num) k
      have e : ((1 : Int) - 4 ^ k) - 1 = -((4 : Int) ^ k) := by ring
      rw [e, dvd_neg]
      push_cast
      exact h24
    have hy := hk ((1 : Int) - 4 ^ k) hdvd2
    have h3 : (3 : Int) ∣ (1 : Int) - 4 ^ k := by
      have h := sub_dvd_pow_sub_pow (4 : Int) 1 k
      have e1 : (4 : Int) - 1 = 3 := by norm_num
      have e2 : (1 : Int) - 4 ^ k = -((4 : Int) ^ k - 1 ^ k) := by ring
      rw [e1] at h
      rw [e2, dvd_neg]
      exact h
    obtain ⟨c, hc⟩ := h3
    exact (hiff ⟨(1 : Int) - 4 ^ k, rfl⟩).2 hy ⟨c, hc.symm⟩
  have p3g : ¬ OMA.S_mo_443742.IsHausdorff (cohomTop twoAdicComplex3 1) :=
    fun h => p3h ((hausIff twoAdicComplex3 1).1 h)
  have p4a : OMA.S_mo_443742.IsClosed (cocycleTop twoAdicComplex2 1)
      (coboundarySub twoAdicComplex2 1) := by
    refine ⟨fun x : Int => ¬ ∃ w : Int, 2 * w = x, ?_, fun _ => Iff.rfl⟩
    intro x hx
    refine ⟨1, fun y hy hyw => hx ?_⟩
    obtain ⟨w, hw⟩ := hyw
    obtain ⟨c, hc⟩ := hy
    have hc' : y - x = 2 * c := by
      rw [hc]
      norm_num
    exact ⟨w - c, by omega⟩
  have p4b : OMA.S_mo_443742.IsHausdorff (cohomTop twoAdicComplex2 1) :=
    (hausIff twoAdicComplex2 1).2 p4a
  have k3 : ∀ u : Int, (2 : Int) * 0 = u * 1 + -u := by
    intro u
    ring
  have p4c : ∃ inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1,
      OMA.S_mo_443742.Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv ∧
      (∀ a : Cohom discComplex2 1,
        inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a) ∧
      (∀ y : Cohom twoAdicComplex2 1,
        kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y) := by
    refine ⟨Quotient.lift (fun z => Quotient.mk (cohomSetoid discComplex2 1) ⟨z.val, rfl⟩)
      (fun a b hab => Quotient.sound hab), ?_, ?_, ?_⟩
    · intro U _
      refine ⟨fun x : Int => U (Quotient.mk (cohomSetoid discComplex2 1) ⟨x, rfl⟩), ?_,
        fun _ => Iff.rfl⟩
      intro x hx
      refine ⟨1, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := hy
      have hc' : y - x = 2 * c := by
        rw [hc]
        norm_num
      have heq : Quotient.mk (cohomSetoid discComplex2 1) ⟨y, rfl⟩ =
          Quotient.mk (cohomSetoid discComplex2 1) ⟨x, rfl⟩ := by
        apply Quotient.sound
        have hc'' : (2 : Int) * c = y + -x := by omega
        exact ⟨c, hc''⟩
      show U (Quotient.mk (cohomSetoid discComplex2 1) ⟨y, rfl⟩)
      rw [heq]
      exact hx
    · intro a
      obtain ⟨z, rfl⟩ := Quotient.exists_rep (s := cohomSetoid discComplex2 1) a
      apply Quotient.sound
      exact ⟨(0 : Int), k3 z.val⟩
    · intro y
      obtain ⟨z, rfl⟩ := Quotient.exists_rep (s := cohomSetoid twoAdicComplex2 1) y
      apply Quotient.sound
      exact ⟨(0 : Int), k3 z.val⟩
  exact ⟨hausIff, contMap, hEquivPart, kunnethCont, injHaus, zeroDiff,
    ⟨p3a, p3b, p3c, p3d, p3e, p3f, p3g, p3h⟩, ⟨p4a, p4b, p4c⟩⟩
