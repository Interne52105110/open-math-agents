import OMAStatements.S_mo_440197
import Mathlib

/-!
Pushout along an isomorphism: the universal property gives a retraction u of i1, and
uniqueness of the mediating map to P itself gives i1 u = id. A homomorphism with trivial
kernel is injective, so exactness plus the lifting map makes proj bijective. The blow-up
diagram is then a chain of these facts, and the examples are explicit.
-/

open OMA.S_mo_440197 in
theorem OMA.solution : type_of% @OMA.S_mo_440197.main := by
  have hinjker : ∀ (A B : Grp) (f : GrpHom A B),
      (∀ a, f.toFun a = B.one → a = A.one) → Function.Injective f.toFun := by
    intro A B f hk a b hab
    have h1 : f.toFun (A.mul a (A.inv b)) = B.one := by
      rw [f.map_mul, hab, ← f.map_mul, A.mul_inv, f.map_one]
    have h2 := hk _ h1
    calc a = A.mul a A.one := (A.mul_one a).symm
      _ = A.mul a (A.mul (A.inv b) b) := by rw [A.inv_mul]
      _ = A.mul (A.mul a (A.inv b)) b := (A.mul_assoc _ _ _).symm
      _ = b := by rw [h2, A.one_mul]
  have hL : ∀ L : FiberBundleLES, (∀ a : L.pi1F.G, L.incl.toFun a = L.pi1E.one) →
      Function.Bijective L.proj.toFun := by
    intro L h
    refine ⟨hinjker _ _ L.proj ?_, fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩⟩
    intro e he
    obtain ⟨a, ha⟩ := (L.exact_E e).mp he
    rw [← ha]
    exact h a
  have hP1 : ∀ (K G1 G2 P : Grp) (f : GrpHom K G1) (g : GrpIso K G2)
      (i1 : GrpHom G1 P) (i2 : GrpHom G2 P),
      IsGrpPushout f g.toHom i1 i2 → Function.Bijective i1.toFun := by
    intro K G1 G2 P f g i1 i2 hp
    obtain ⟨hcomm, huniv⟩ := hp
    obtain ⟨u, hu1, hu2, _⟩ := huniv G1 ⟨fun x => x, fun _ _ => rfl, rfl⟩
      ⟨fun y => f.toFun (g.invHom.toFun y),
        by
          intro x y
          show f.toFun (g.invHom.toFun (G2.mul x y)) =
            G1.mul (f.toFun (g.invHom.toFun x)) (f.toFun (g.invHom.toFun y))
          rw [g.invHom.map_mul, f.map_mul],
        by
          show f.toFun (g.invHom.toFun G2.one) = G1.one
          rw [g.invHom.map_one, f.map_one]⟩
      (fun k => by
        show f.toFun k = f.toFun (g.invHom.toFun (g.toHom.toFun k))
        rw [g.left_inv])
    have hu1' : ∀ x, u.toFun (i1.toFun x) = x := hu1
    have hu2' : ∀ y, u.toFun (i2.toFun y) = f.toFun (g.invHom.toFun y) := hu2
    obtain ⟨w, _, _, hw⟩ := huniv P i1 i2 hcomm
    have hc2 : ∀ y, i1.toFun (u.toFun (i2.toFun y)) = i2.toFun y := by
      intro y
      rw [hu2' y, hcomm, g.right_inv]
    have hc := hw ⟨fun p => i1.toFun (u.toFun p),
        by
          intro x y
          show i1.toFun (u.toFun (P.mul x y)) =
            P.mul (i1.toFun (u.toFun x)) (i1.toFun (u.toFun y))
          rw [u.map_mul, i1.map_mul],
        by
          show i1.toFun (u.toFun P.one) = P.one
          rw [u.map_one, i1.map_one]⟩
      (fun x => congrArg i1.toFun (hu1' x)) hc2
    have hid := hw ⟨fun x => x, fun _ _ => rfl, rfl⟩ (fun _ => rfl) (fun _ => rfl)
    refine ⟨fun a b hab => (hu1' a).symm.trans ((congrArg u.toFun hab).trans (hu1' b)), ?_⟩
    intro p
    exact ⟨u.toFun p, (hc p).trans (hid p).symm⟩
  have key1 : ∀ (S C : Grp) (L : FiberBundleLES) (hE : L.pi1E = S) (hB : L.pi1B = C)
      (p : GrpHom S C), (∀ s, p.toFun s = hB ▸ L.proj.toFun (hE.symm ▸ s)) →
      Function.Bijective L.proj.toFun → Function.Bijective p.toFun := by
    intro S C L hE hB p hp hb
    subst hE
    subst hB
    have he : p.toFun = L.proj.toFun := funext hp
    rw [he]
    exact hb
  have mkIso : ∀ (A B : Grp) (f : GrpHom A B), Function.Bijective f.toFun →
      ∃ g : GrpIso A B, g.toHom = f := by
    intro A B f hb
    refine ⟨⟨f, ⟨Function.surjInv hb.2, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · intro x y
      apply hb.1
      rw [f.map_mul, Function.surjInv_eq hb.2, Function.surjInv_eq hb.2,
        Function.surjInv_eq hb.2]
    · apply hb.1
      rw [Function.surjInv_eq hb.2, f.map_one]
    · intro x
      exact hb.1 (Function.surjInv_eq hb.2 (f.toFun x))
    · intro y
      exact Function.surjInv_eq hb.2 y
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro K G1 G2 P f g i1 i2 h
    exact hP1 K G1 G2 P f g i1 i2 h
  · intro L
    exact ⟨fun ht => hL L (fun a => by rw [ht a]; exact L.incl.map_one),
      fun hs => hL L (fun a => (L.exact_F a).mpr (hs a))⟩
  · intro D
    have hpS : Function.Bijective D.pS.toFun :=
      key1 _ _ D.sphereBundle D.sphere_E D.sphere_B D.pS D.pS_eq
        (hL D.sphereBundle (fun a => by
          rw [D.sphere_fiber_trivial a]
          exact D.sphereBundle.incl.map_one))
    have hpE : Function.Bijective D.pE.toFun :=
      key1 _ _ D.projBundle D.proj_E D.proj_B D.pE D.pE_eq
        (hL D.projBundle (fun a => by
          rw [D.proj_fiber_trivial a]
          exact D.projBundle.incl.map_one))
    have hqE : Function.Bijective D.qE.toFun := by
      constructor
      · intro a b hab
        apply hpS.1
        rw [← D.bundle_comm, ← D.bundle_comm, hab]
      · intro e
        obtain ⟨s, hs⟩ := hpS.2 (D.pE.toFun e)
        refine ⟨s, hpE.1 ?_⟩
        rw [D.bundle_comm, hs]
    have hiU : Function.Bijective D.iU.toFun := by
      obtain ⟨gS, hgS⟩ := mkIso _ _ D.pS hpS
      refine hP1 _ _ _ _ D.fM gS D.iU D.iC ?_
      rw [hgS]
      exact D.svk_M
    have hiU' : Function.Bijective D.iU'.toFun := by
      obtain ⟨gq, hgq⟩ := mkIso _ _ D.qE hqE
      refine hP1 _ _ _ _ D.fM' gq D.iU' D.iE ?_
      rw [hgq]
      exact D.svk_M'
    have hpi : Function.Bijective D.piStar.toFun := by
      constructor
      · intro m1 m2 h
        obtain ⟨u1, rfl⟩ := hiU'.2 m1
        obtain ⟨u2, rfl⟩ := hiU'.2 m2
        rw [D.blowup_comm, D.blowup_comm] at h
        have h' := hiU.1 h
        have hu : u1 = u2 :=
          (D.psi.left_inv u1).symm.trans
            ((congrArg D.psi.invHom.toFun h').trans (D.psi.left_inv u2))
        rw [hu]
      · intro m
        obtain ⟨u, rfl⟩ := hiU.2 m
        refine ⟨D.iU'.toFun (D.psi.invHom.toFun u), ?_⟩
        rw [D.blowup_comm, D.psi.right_inv]
    refine ⟨hpS, hpE, hqE, hiU, hiU', hpi, ?_, ?_⟩
    · intro hM a'
      exact hpi.1 ((hM (D.piStar.toFun a')).trans D.piStar.map_one.symm)
    · intro hM' a
      obtain ⟨a', rfl⟩ := hpi.2 a
      rw [hM' a']
      exact D.piStar.map_one
  · refine ⟨⟨intGrp, intGrp, unitGrp, unitGrp, ⟨fun x => x, fun _ _ => rfl, rfl⟩,
      ⟨fun _ => (), fun _ _ => rfl, rfl⟩, ⟨fun x => x, fun _ _ => rfl, rfl⟩,
      fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩,
      fun e => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩,
      fun x => x, fun _ => rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro h
      have h1 : (1 : Int) = 0 := h (1 : Int)
      exact absurd h1 (by decide)
    · exact ⟨fun _ _ _ => rfl, fun b => ⟨b, rfl⟩⟩
  · intro h
    have h1 : (true : Bool) = false := h true
    exact absurd h1 (by decide)
  · refine ⟨fun g => ?_⟩
    have e : ∀ a b : Unit, a = b := fun _ _ => rfl
    have e' : g.toHom.toFun true = g.toHom.toFun false :=
      e (g.toHom.toFun true) (g.toHom.toFun false)
    have h1 : g.invHom.toFun (g.toHom.toFun true) = true := g.left_inv true
    have h2 : g.invHom.toFun (g.toHom.toFun false) = false := g.left_inv false
    rw [e'] at h1
    have h3 : (true : Bool) = false := h1.symm.trans h2
    exact absurd h3 (by decide)
