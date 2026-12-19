import OMAStatements.S_mo_379448
import Mathlib

/-!
We equip every `RGMod` with the evident Mathlib `AddCommGroup` structure and the finite group
with a `Fintype` structure coming from its duplicate-free enumeration, so that `sumOverG`
becomes a `Finset` sum and `altSign` becomes multiplication by a sign in `ℤ`.
The contracting homotopy identity is then the usual telescoping computation: the face maps of
`snocG g x` are computed explicitly, the sums over `x` are commuted with the face sums, and the
last face is reindexed by left multiplication. The Reynolds statements are direct averaging
arguments, and the mod `ℓ` example is the identity cocycle, which is not a coboundary because
coboundaries of a trivial module vanish in degree one.
-/

open OMA.S_mo_379448 in
theorem OMA.solution : type_of% @OMA.S_mo_379448.main := by
  let AG : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G), AddCommGroup M.carrier := fun M =>
    { add := M.add
      zero := M.zero
      neg := M.neg
      add_assoc := M.add_assoc
      zero_add := M.zero_add
      add_zero := fun a => (M.add_comm a M.zero).trans (M.zero_add a)
      add_comm := M.add_comm
      neg_add_cancel := fun a => (M.add_comm (M.neg a) a).trans (M.add_neg a)
      nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
      zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩) }
  let DE : ∀ G : FinGroup, DecidableEq G.carrier := fun _ => Classical.decEq _
  let FT : ∀ G : FinGroup, Fintype G.carrier := fun G =>
    ⟨G.elems.toFinset, fun x => List.mem_toFinset.mpr (G.mem_elems x)⟩
  have hA : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a b : M.carrier),
      M.add a b = a + b := fun _ _ _ => rfl
  have hN : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : M.carrier),
      M.neg a = -a := fun _ _ => rfl
  have hZ : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G), M.zero = (0 : M.carrier) :=
    fun _ => rfl
  have hmod : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (l : List M.carrier),
      modSum M l = l.sum := by
    intro R G M l
    induction l with
    | nil => rfl
    | cons a l ih => exact (congrArg (M.add a) ih).trans List.sum_cons.symm
  have hsum : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (φ : G.carrier → M.carrier),
      sumOverG M φ = ∑ x, φ x := by
    intro R G M φ
    exact (hmod M _).trans (List.sum_toFinset φ G.nodup_elems).symm
  have hcard : ∀ G : FinGroup, Fintype.card G.carrier = G.order := fun G =>
    List.toFinset_card_of_nodup G.nodup_elems
  let actHom : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : G.carrier),
      M.carrier →+ M.carrier := fun M a => AddMonoidHom.mk' (M.act a) (M.act_add a)
  let smulHom : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (r : R.carrier),
      M.carrier →+ M.carrier := fun M r => AddMonoidHom.mk' (M.smul r) (M.smul_add r)
  have hactSum : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : G.carrier)
      (φ : G.carrier → M.carrier), M.act a (∑ x, φ x) = ∑ x, M.act a (φ x) :=
    fun M a φ => map_sum (actHom M a) φ Finset.univ
  have hactZ : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : G.carrier) (n : ℤ)
      (y : M.carrier), M.act a (n • y) = n • M.act a y :=
    fun M a n y => map_zsmul (actHom M a) n y
  have hactZero : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : G.carrier),
      M.act a 0 = 0 := fun M a => map_zero (actHom M a)
  have hsA : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (r : R.carrier) (a b : M.carrier),
      M.smul r (a + b) = M.smul r a + M.smul r b := fun M r a b => M.smul_add r a b
  have hsN : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (r : R.carrier) (a : M.carrier),
      M.smul r (-a) = -M.smul r a := fun M r a => map_neg (smulHom M r) a
  have hsZ : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (r : R.carrier) (n : ℤ)
      (y : M.carrier), M.smul r (n • y) = n • M.smul r y :=
    fun M r n y => map_zsmul (smulHom M r) n y
  have hsZero : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (r : R.carrier),
      M.smul r 0 = 0 := fun M r => map_zero (smulHom M r)
  have hsmul0 : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (y : M.carrier),
      M.smul R.zero y = 0 := by
    intro R G M y
    have h := M.add_smul R.zero R.zero y
    rw [R.zero_add, hA] at h
    calc M.smul R.zero y = M.smul R.zero y + M.smul R.zero y - M.smul R.zero y := by abel
    _ = 0 := by rw [← h, sub_self]
  have hofNat : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (n : ℕ) (y : M.carrier),
      M.smul (R.ofNat n) y = n • y := by
    intro R G M n y
    induction n with
    | zero => rw [zero_nsmul]; exact hsmul0 M y
    | succ n ih =>
      rw [succ_nsmul, ← ih]
      exact (M.add_smul (R.ofNat n) R.one y).trans (congrArg (M.add _) (M.one_smul y))
  have hreindex : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a : G.carrier)
      (ψ : G.carrier → M.carrier), ∑ x, ψ (G.mul a x) = ∑ x, ψ x := by
    intro R G M a ψ
    refine Fintype.sum_bijective (G.mul a)
      ⟨fun ⦃x y⦄ hxy => ?_, fun y => ⟨G.mul (G.inv a) y, ?_⟩⟩ _ _ (fun _ => rfl)
    · have h2 := congrArg (G.mul (G.inv a)) hxy
      rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h2
    · rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  obtain ⟨sg, hsg⟩ : ∃ sg : ℕ → ℤ, ∀ i, sg i = if i % 2 = 0 then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hsgS : ∀ i, sg (i + 1) = -sg i := by
    intro i
    rw [hsg, hsg]
    split_ifs <;> omega
  have hsgSq : ∀ i, sg i * sg i = 1 := by
    intro i
    rw [hsg]
    split_ifs <;> norm_num
  have hAlt : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (i : ℕ) (x : M.carrier),
      altSign M i x = sg i • x := by
    intro R G M i x
    rw [hsg]
    by_cases h : i % 2 = 0
    · simp [altSign, h]
    · simp [altSign, h, hN]
  -- the contracting homotopy identity
  have identity : ∀ (R : CommRingR) (G : FinGroup) (M : RGMod R G) (s : Nat)
      (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier),
      M.add (coboundary M s (avgHomotopy M s f) g)
            (avgHomotopy M (s + 1) (coboundary M (s + 1) f) g) =
      M.smul (R.ofNat G.order) (f g) := by
    intro R G M s f g
    have I1 : ∀ (h : Fin (s + 1) → G.carrier) (x : G.carrier),
        face0 (snocG h x) = snocG (face0 h) x := by
      intro h x
      funext j
      by_cases hj : (j : ℕ) < s
      · simp [face0, snocG, hj]
      · simp [face0, snocG, hj]
    have I2 : ∀ (h : Fin (s + 1) → G.carrier) (x : G.carrier) (k : ℕ), k ≤ s →
        faceMid k (snocG h x) = snocG (faceMid k h) x := by
      intro h x k hk
      funext j
      have hj := j.isLt
      simp only [faceMid, snocG]
      grind
    have I3 : ∀ (h : Fin (s + 1) → G.carrier) (x : G.carrier),
        faceMid (s + 1) (snocG h x) = snocG (faceLast h) (G.mul (h ⟨s, by omega⟩) x) := by
      intro h x
      funext j
      have hj := j.isLt
      simp only [faceMid, snocG, faceLast]
      grind
    have I4 : ∀ (h : Fin (s + 1) → G.carrier) (x : G.carrier), faceLast (snocG h x) = h := by
      intro h x
      funext j
      have hj : ¬ s < (j : ℕ) := by
        have := j.isLt
        omega
      simp [faceLast, snocG, hj]
    have I5 : ∀ (h : Fin (s + 1) → G.carrier) (x : G.carrier),
        snocG h x ⟨0, by omega⟩ = h ⟨0, by omega⟩ := by
      intro h x
      simp [snocG]
    have M1 : ∀ (x : G.carrier) (j : ℕ), j ≤ s →
        coboundaryMid M (s + 1) f (snocG g x) j =
          coboundaryMid M s (fun h => f (snocG h x)) g j := by
      intro x j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [coboundaryMid]
        rw [ih (by omega), I2 g x (j + 1) hj]
    have M2 : ∀ (Φ : G.carrier → (Fin s → G.carrier) → M.carrier) (j : ℕ),
        ∑ x, coboundaryMid M s (Φ x) g j = coboundaryMid M s (fun h => ∑ x, Φ x h) g j := by
      intro Φ j
      induction j with
      | zero => exact Finset.sum_const_zero
      | succ j ih =>
        simp only [coboundaryMid, hA, hAlt]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ih]
    have M3 : ∀ (c : ℤ) (Φ : (Fin s → G.carrier) → M.carrier) (j : ℕ),
        coboundaryMid M s (fun h => c • Φ h) g j = c • coboundaryMid M s Φ g j := by
      intro c Φ j
      induction j with
      | zero => exact (smul_zero c).symm
      | succ j ih =>
        simp only [coboundaryMid, hA, hAlt]
        rw [ih, smul_add, smul_comm c (sg (j + 1))]
    have hav : avgHomotopy M s f = fun h => sg (s + 1) • ∑ x, f (snocG h x) := by
      funext h
      simp only [avgHomotopy, hAlt, hsum]
    have hpt : ∀ x, coboundary M (s + 1) f (snocG g x) =
        M.act (g ⟨0, by omega⟩) (f (snocG (face0 g) x)) +
        (coboundaryMid M s (fun h => f (snocG h x)) g s +
          sg (s + 1) • f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x))) +
        sg (s + 1 + 1) • f g := by
      intro x
      simp only [coboundary, coboundaryMid, hA, hAlt]
      rw [I5, I1, M1 x s le_rfl, I3, I4]
    have hr : ∑ x, f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x)) =
        ∑ x, f (snocG (faceLast g) x) :=
      hreindex M _ (fun y => f (snocG (faceLast g) y))
    have hS : ∑ x, coboundary M (s + 1) f (snocG g x) =
        M.act (g ⟨0, by omega⟩) (∑ x, f (snocG (face0 g) x)) +
        (coboundaryMid M s (fun h => ∑ x, f (snocG h x)) g s +
          sg (s + 1) • ∑ x, f (snocG (faceLast g) x)) +
        Fintype.card G.carrier • sg (s + 1 + 1) • f g := by
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hactSum, M2,
        ← Finset.smul_sum, hr]
    have hL : coboundary M s (avgHomotopy M s f) g =
        M.act (g ⟨0, by omega⟩) (sg (s + 1) • ∑ x, f (snocG (face0 g) x)) +
        sg (s + 1) • coboundaryMid M s (fun h => ∑ x, f (snocG h x)) g s +
        sg (s + 1) • sg (s + 1) • ∑ x, f (snocG (faceLast g) x) := by
      rw [hav]
      simp only [coboundary, hA, hAlt]
      rw [M3]
    have hR : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g =
        sg (s + 1 + 1) • ∑ x, coboundary M (s + 1) f (snocG g x) := by
      simp only [avgHomotopy, hAlt, hsum]
    rw [hA, hL, hR, hS, hofNat, ← hcard G, hactZ, hsgS (s + 1)]
    linear_combination (norm := module) hsgSq (s + 1) • (Fintype.card G.carrier • f g)
  -- vanishing when the order is invertible
  have vanish : ∀ (R : CommRingR) (G : FinGroup) (M : RGMod R G),
      IsUnitR R (R.ofNat G.order) →
      ∀ (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier),
        IsCocycle M (s + 1) f → IsCoboundary M s f := by
    intro R G M hu s f hf
    obtain ⟨v, hv⟩ := hu
    have hf' : ∀ g, coboundary M (s + 1) f g = 0 := hf
    have Lmid : ∀ (φ : (Fin s → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) (j : ℕ),
        coboundaryMid M s (fun h => M.smul v (φ h)) g j = M.smul v (coboundaryMid M s φ g j) := by
      intro φ g j
      induction j with
      | zero => exact (hsZero M v).symm
      | succ j ih =>
        simp only [coboundaryMid, hA, hAlt]
        rw [ih, hsA, hsZ]
    refine ⟨fun h => M.smul v (avgHomotopy M s f h), fun g => ?_⟩
    have hid := identity R G M s f g
    have h0 : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g = 0 := by
      simp only [avgHomotopy, hAlt, hsum, hf', Finset.sum_const_zero, smul_zero]
    rw [hA, h0, add_zero] at hid
    simp only [coboundary, hA, hAlt] at hid ⊢
    rw [Lmid, M.act_smul, ← hsZ, ← hsA, ← hsA, hid, ← M.mul_smul, R.mul_comm, hv, M.one_smul]
  -- Reynolds operator
  have reyInv : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (c : R.carrier)
      (x : M.carrier), IsGInv M (reynolds M c x) := by
    intro R G M c x g
    show M.act g (M.smul c (sumOverG M (fun h => M.act h x))) =
      M.smul c (sumOverG M (fun h => M.act h x))
    rw [M.act_smul, hsum, hactSum]
    congr 1
    simp only [← M.act_mul]
    exact hreindex M g (fun h => M.act h x)
  have reyFix : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (c : R.carrier),
      R.mul (R.ofNat G.order) c = R.one → ∀ x, IsGInv M x → reynolds M c x = x := by
    intro R G M c hc x hx
    have hx' : ∀ g, M.act g x = x := hx
    show M.smul c (sumOverG M (fun h => M.act h x)) = x
    rw [hsum]
    simp only [hx', Finset.sum_const, Finset.card_univ, hcard]
    rw [← hofNat, ← M.mul_smul, R.mul_comm, hc, M.one_smul]
  have sumMap : ∀ {R : CommRingR} {G : FinGroup} (M N : RGMod R G) (φ : M.carrier → N.carrier),
      (∀ a b, φ (M.add a b) = N.add (φ a) (φ b)) → (∀ c a, φ (M.smul c a) = N.smul c (φ a)) →
      ∀ (c : R.carrier) (ψ : G.carrier → M.carrier),
      φ (M.smul c (sumOverG M ψ)) = N.smul c (sumOverG N (fun g => φ (ψ g))) := by
    intro R G M N φ hφa hφs c ψ
    rw [hφs, hsum, hsum]
    exact congrArg (N.smul c) (map_sum (AddMonoidHom.mk' φ hφa) ψ Finset.univ)
  have reyMap : ∀ {R : CommRingR} {G : FinGroup} (M N : RGMod R G) (φ : M.carrier → N.carrier),
      (∀ a b, φ (M.add a b) = N.add (φ a) (φ b)) → (∀ c a, φ (M.smul c a) = N.smul c (φ a)) →
      (∀ g a, φ (M.act g a) = N.act g (φ a)) →
      ∀ (c : R.carrier) (x : M.carrier), φ (reynolds M c x) = reynolds N c (φ x) := by
    intro R G M N φ hφa hφs hφg c x
    show φ (M.smul c (sumOverG M (fun h => M.act h x))) =
      N.smul c (sumOverG N (fun h => N.act h (φ x)))
    rw [sumMap M N φ hφa hφs]
    simp only [hφg]
  have reyZero : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (c : R.carrier),
      reynolds M c M.zero = M.zero := by
    intro R G M c
    show M.smul c (sumOverG M (fun h => M.act h M.zero)) = M.zero
    rw [hsum]
    simp only [hZ, hactZero, Finset.sum_const_zero, hsZero]
  have reySub : ∀ {R : CommRingR} {G : FinGroup} (M : RGMod R G) (c : R.carrier),
      R.mul (R.ofNat G.order) c = R.one → ∀ z,
      M.sub (reynolds M c z) z = M.smul c (sumOverG M (fun g => M.sub (M.act g z) z)) := by
    intro R G M c hc z
    simp only [reynolds, RGMod.sub, hA, hN, hsum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, hcard]
    rw [hsA, hsN, ← hofNat, ← M.mul_smul, R.mul_comm, hc, M.one_smul]
  have part2 : ∀ (R : CommRingR) (G : FinGroup) (C : RGComplex R G) (invOrd : R.carrier),
      R.mul (R.ofNat G.order) invOrd = R.one →
      ∀ r : Nat,
        (∀ x, IsGInv (C.obj r) (reynolds (C.obj r) invOrd x)) ∧
        (∀ x, IsGInv (C.obj r) x → reynolds (C.obj r) invOrd x = x) ∧
        (∀ x, C.d r (reynolds (C.obj r) invOrd x) =
          reynolds (C.obj (r + 1)) invOrd (C.d r x)) ∧
        (∀ z, IsGInv (C.obj r) z → IsComplexCoboundary C r z → IsInvCoboundary C r z) ∧
        (∀ z, C.d r z = (C.obj (r + 1)).zero →
          (∀ g, IsComplexCoboundary C r ((C.obj r).sub ((C.obj r).act g z) z)) →
          ∃ z', IsGInv (C.obj r) z' ∧ C.d r z' = (C.obj (r + 1)).zero ∧
            IsComplexCoboundary C r ((C.obj r).sub z' z)) := by
    intro R G C invOrd hI r
    have dmap : ∀ k x, C.d k (reynolds (C.obj k) invOrd x) =
        reynolds (C.obj (k + 1)) invOrd (C.d k x) := fun k x =>
      reyMap (C.obj k) (C.obj (k + 1)) (C.d k) (C.d_add k) (C.d_smul k) (C.d_act k) invOrd x
    refine ⟨fun x => reyInv (C.obj r) invOrd x, fun x hx => reyFix (C.obj r) invOrd hI x hx,
      dmap r, ?_, ?_⟩
    · cases r with
      | zero => intro z _ hz; exact hz
      | succ r =>
        rintro z hz ⟨b, rfl⟩
        exact ⟨reynolds (C.obj r) invOrd b, reyInv (C.obj r) invOrd b,
          by rw [dmap, reyFix _ _ hI _ hz]⟩
    · cases r with
      | zero =>
        intro z hz hcls
        have hinv : IsGInv (C.obj 0) z := by
          intro g
          have h1 : (C.obj 0).act g z + -z = 0 := hcls g
          exact add_neg_eq_zero.mp h1
        refine ⟨reynolds (C.obj 0) invOrd z, reyInv _ _ _, by rw [dmap, hz, reyZero], ?_⟩
        show (C.obj 0).sub (reynolds (C.obj 0) invOrd z) z = (C.obj 0).zero
        rw [reyFix _ _ hI _ hinv]
        exact (C.obj 0).add_neg z
      | succ r =>
        intro z hz hcls
        have hcls' : ∀ g, ∃ b, C.d r b = (C.obj (r + 1)).sub ((C.obj (r + 1)).act g z) z := hcls
        choose b hb using hcls'
        refine ⟨reynolds _ invOrd z, reyInv _ _ _, by rw [dmap, hz, reyZero],
          (C.obj r).smul invOrd (sumOverG (C.obj r) b), ?_⟩
        rw [sumMap (C.obj r) (C.obj (r + 1)) (C.d r) (C.d_add r) (C.d_smul r), reySub _ _ hI]
        simp only [hb]
  have part3 : ∀ (ell : Nat) (hell : 2 ≤ ell),
      ∃ f : (Fin 1 → (ZModGroup ell hell).carrier) → (ZModTrivMod ell hell).carrier,
        IsCocycle (ZModTrivMod ell hell) 1 f ∧ ¬ IsCoboundary (ZModTrivMod ell hell) 0 f := by
    intro ell hell
    refine ⟨fun g => g 0, fun g => ?_, ?_⟩
    · let a : (ZModTrivMod ell hell).carrier := g 0
      let b : (ZModTrivMod ell hell).carrier := g 1
      show b + (0 + -(a + b)) + a = 0
      abel
    · rintro ⟨c, hc⟩
      let g1 : Fin (0 + 1) → (ZModGroup ell hell).carrier := fun _ => (⟨1, by omega⟩ : Fin ell)
      have h := hc g1
      let y : (ZModTrivMod ell hell).carrier := c (face0 g1)
      have h' : y + 0 + -y = (⟨1, by omega⟩ : Fin ell) := h
      rw [add_zero, add_neg_cancel] at h'
      have h1 : (0 : ℕ) = 1 := congrArg Fin.val h'
      omega
  exact ⟨fun R G M s f g => identity R G M s f g, vanish, part2, part3⟩
