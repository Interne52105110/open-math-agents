import OMAStatements.S_mo_352639
import Mathlib

/-!
All parts are elementary group theory with a central `Z/2`-extension. The obstruction
cocycle is obtained from exactness of the extension; lifts correspond to coboundaries by
splitting every lift as `incl b * sec g`. On `RP^2` the obstruction is nonzero on exactly one
triangle, while every edge lies on exactly two triangles, so a parity count rules out a
coboundary.
-/

open OMA.S_mo_352639 in
theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  have hinj : ∀ (G Gt : Type) (gG : Grp G) (gGt : Grp Gt) (ext : CentralZ2Ext G Gt gG gGt)
      (a b : Bool), ext.incl a = ext.incl b → a = b := by
    intro G Gt gG gGt ext a b h
    cases a <;> cases b
    · rfl
    · exact absurd (h.symm.trans ext.incl_false) ext.incl_true_ne
    · exact absurd (h.trans ext.incl_false) ext.incl_true_ne
    · rfl
  have hrc : ∀ (Gt : Type) (gGt : Grp Gt) (x y z : Gt), gGt.mul x z = gGt.mul y z → x = y := by
    intro Gt gGt x y z h
    have h1 := congrArg (fun t => gGt.mul t (gGt.inv z)) h
    simp only [gGt.mul_assoc, gGt.mul_inv, gGt.mul_one] at h1
    exact h1
  have hnorm : ∀ (G Gt : Type) (gG : Grp G) (gGt : Grp Gt) (ext : CentralZ2Ext G Gt gG gGt)
      (a b : Bool) (x y : Gt),
      gGt.mul (gGt.mul (ext.incl a) x) (gGt.mul (ext.incl b) y) =
        gGt.mul (ext.incl (xor a b)) (gGt.mul x y) := by
    intro G Gt gG gGt ext a b x y
    rw [gGt.mul_assoc, ← gGt.mul_assoc x, ← ext.incl_central b x,
      gGt.mul_assoc (ext.incl b) x y, ← gGt.mul_assoc (ext.incl a) (ext.incl b) (gGt.mul x y),
      ext.incl_mul]
  have hsplit : ∀ (G Gt : Type) (gG : Grp G) (gGt : Grp Gt) (ext : CentralZ2Ext G Gt gG gGt)
      (x y : Gt), ext.proj x = ext.proj y → ∃ z : Bool, x = gGt.mul (ext.incl z) y := by
    intro G Gt gG gGt ext x y h
    obtain ⟨z, hz⟩ := ext.ker_exact (gGt.mul x (gGt.inv y)) (by
      rw [ext.proj_mul, ext.proj_inv, h, gG.mul_inv])
    refine ⟨z, ?_⟩
    rw [← hz, gGt.mul_assoc, gGt.inv_mul, gGt.mul_one]
  have part1 : ∀ (G Gtilde : Type) (gG : Grp G) (gGt : Grp Gtilde)
      (ext : CentralZ2Ext G Gtilde gG gGt) (I : Type) (cov : CechCover I)
      (c : Cech1Cocycle gG cov),
      ∃ w : I → I → I → Bool,
        IsW2Obstruction gG gGt ext c w ∧
        IsZ2Cocycle cov w ∧
        (Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w) := by
    intro G Gt gG gGt ext I cov c
    have hex : ∀ i j k, ∃ z : Bool, cov.ov3 i j k → ext.incl z =
        gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k))) (gGt.inv (ext.sec (c.g i k))) := by
      intro i j k
      by_cases h : cov.ov3 i j k
      · have hk : ext.proj (gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k)))
            (gGt.inv (ext.sec (c.g i k)))) = gG.one := by
          rw [ext.proj_mul, ext.proj_mul, ext.proj_inv, ext.proj_sec, ext.proj_sec, ext.proj_sec,
            c.cocycle i j k h, gG.mul_inv]
        obtain ⟨z, hz⟩ := ext.ker_exact _ hk
        exact ⟨z, fun _ => hz.symm⟩
      · exact ⟨false, fun h' => absurd h' h⟩
    choose w hw using hex
    have hws : ∀ i j k, cov.ov3 i j k →
        gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k)) =
          gGt.mul (ext.incl (w i j k)) (ext.sec (c.g i k)) := by
      intro i j k h
      rw [hw i j k h, gGt.mul_assoc _ (gGt.inv _), gGt.inv_mul, gGt.mul_one]
    refine ⟨w, hw, ?_, ?_⟩
    · intro i j k l hjkl hikl hijl hijk
      have e1 : gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k))) (ext.sec (c.g k l)) =
          gGt.mul (ext.incl (xor (w i j k) (w i k l))) (ext.sec (c.g i l)) := by
        rw [hws i j k hijk, gGt.mul_assoc, hws i k l hikl, ← gGt.mul_assoc, ext.incl_mul]
      have e2 : gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k))) (ext.sec (c.g k l)) =
          gGt.mul (ext.incl (xor (w j k l) (w i j l))) (ext.sec (c.g i l)) := by
        rw [gGt.mul_assoc, hws j k l hjkl, ← gGt.mul_assoc, ← ext.incl_central, gGt.mul_assoc,
          hws i j l hijl, ← gGt.mul_assoc, ext.incl_mul]
      have h3 := hinj _ _ _ _ _ _ _ (hrc _ _ _ _ _ (e1.symm.trans e2))
      revert h3
      cases w i j k <;> cases w i k l <;> cases w j k l <;> cases w i j l <;> decide
    · constructor
      · rintro ⟨L⟩
        have hb : ∀ i j, ∃ z : Bool,
            L.gtilde i j = gGt.mul (ext.incl z) (ext.sec (c.g i j)) := fun i j =>
          hsplit _ _ _ _ ext _ _ (by rw [L.proj_eq, ext.proj_sec])
        choose b hb using hb
        refine ⟨b, ?_, ?_⟩
        · intro i
          have h1 := hb i i
          rw [L.diag i, c.diag i, ext.sec_one, gGt.mul_one] at h1
          exact hinj _ _ _ _ _ _ _ (h1.symm.trans ext.incl_false.symm)
        · intro i j k h
          have h1 := L.cocycle i j k h
          rw [hb i j, hb j k, hb i k, hnorm _ _ _ _ ext, hws i j k h, ← gGt.mul_assoc,
            ext.incl_mul] at h1
          have h2 := hinj _ _ _ _ _ _ _ (hrc _ _ _ _ _ h1)
          revert h2
          cases w i j k <;> cases b i j <;> cases b j k <;> cases b i k <;> decide
      · rintro ⟨b, hb0, hb⟩
        refine ⟨⟨fun i j => gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j)), ?_, ?_, ?_⟩⟩
        · intro i j
          show ext.proj (gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j))) = c.g i j
          rw [ext.proj_mul, ext.proj_incl, ext.proj_sec, gG.one_mul]
        · intro i
          show gGt.mul (ext.incl (b i i)) (ext.sec (c.g i i)) = gGt.one
          rw [hb0 i, ext.incl_false, c.diag i, ext.sec_one, gGt.mul_one]
        · intro i j k h
          show gGt.mul (gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j)))
              (gGt.mul (ext.incl (b j k)) (ext.sec (c.g j k))) =
            gGt.mul (ext.incl (b i k)) (ext.sec (c.g i k))
          rw [hnorm _ _ _ _ ext, hws i j k h, ← gGt.mul_assoc, ext.incl_mul, hb i j k h]
          have e : xor (xor (b i j) (b j k)) (xor (b j k) (xor (b i k) (b i j))) = b i k := by
            cases b i j <;> cases b j k <;> cases b i k <;> rfl
          rw [e]
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO cGL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      exact setup.gs_on_SO _
    · intro P
      exact ⟨⟨fun i j => setup.inclSpin (P.trans i j),
        fun i j => (setup.incl_compat _).trans (congrArg setup.inclSO (P.proj_trans i j)),
        fun i => (congrArg setup.inclSpin (P.diag i)).trans setup.inclSpin_one,
        fun i j k h => (setup.inclSpin_mul _ _).symm.trans
          (congrArg setup.inclSpin (P.cocycle i j k h))⟩⟩
    · intro L
      exact ⟨⟨L.gtilde, L.proj_eq, L.diag, L.cocycle,
        fun _ _ _ _ => (gSpin.mul_assoc _ _ _).symm⟩⟩
    · intro L1 L2
      have hz : ∀ i j, ∃ z : Bool,
          L2.gtilde i j = gSpin.mul (setup.extSO.incl z) (L1.gtilde i j) := fun i j =>
        hsplit _ _ _ _ setup.extSO _ _ (by rw [L1.proj_eq, L2.proj_eq])
      choose z hz using hz
      have hzdiag : ∀ i, z i i = false := by
        intro i
        have h1 := hz i i
        rw [L1.diag i, L2.diag i, gSpin.mul_one] at h1
        exact hinj _ _ _ _ _ _ _ (h1.symm.trans setup.extSO.incl_false.symm)
      refine ⟨⟨z, hzdiag, ?_⟩, hz, ?_⟩
      · intro i j k h
        show xor (z i j) (z j k) = z i k
        have h1 := L2.cocycle i j k h
        rw [hz i j, hz j k, hz i k, hnorm _ _ _ _ setup.extSO, L1.cocycle i j k h] at h1
        exact hinj _ _ _ _ _ _ _ (hrc _ _ _ _ _ h1)
      · constructor
        · rintro ⟨b, hb⟩
          refine ⟨b, fun i j => ?_⟩
          exact hinj _ _ _ _ _ _ _ (hrc _ _ _ _ _ ((hz i j).symm.trans (hb i j)))
        · rintro ⟨b, hb⟩
          refine ⟨b, fun i j => ?_⟩
          rw [hz i j]
          exact congrArg (fun t => gSpin.mul (setup.extSO.incl t) (L1.gtilde i j)) (hb i j)
  · intro GLP GLPt W gGL gGLt gW extGL rho hrho_one hrho_mul I cov cGL L
    exact ⟨⟨fun i j => rho (L.gtilde i j),
      fun i => (congrArg rho (L.diag i)).trans hrho_one,
      fun i j k h => (hrho_mul _ _).symm.trans (congrArg rho (L.cocycle i j k h))⟩,
      fun _ _ => rfl⟩
  · have hT0 : ∀ (x : Bool) (r : Fin 4), z4Ext.incl x = r → r = 0 → x = false := by decide
    have hT2 : ∀ (x : Bool) (r : Fin 4), z4Ext.incl x = r → r = 2 → x = true := by decide
    have hF3 : ∀ x y z u : Bool, u = false → u = xor x (xor y z) →
        (x.toNat + y.toNat + z.toNat) % 2 = 0 := by decide
    have hT3 : ∀ x y z u : Bool, u = true → u = xor x (xor y z) →
        (x.toNat + y.toNat + z.toNat) % 2 = 1 := by decide
    have hnc : ∀ w : Fin 6 → Fin 6 → Fin 6 → Bool,
        IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w →
          ¬ IsZ2Coboundary rp2Cover w := by
      rintro w hw ⟨b, -, hb⟩
      have t1 := hF3 _ _ _ _ (hT0 _ _ (hw 0 1 2 rfl) rfl) (hb 0 1 2 rfl)
      have t2 := hF3 _ _ _ _ (hT0 _ _ (hw 0 2 3 rfl) rfl) (hb 0 2 3 rfl)
      have t3 := hT3 _ _ _ _ (hT2 _ _ (hw 0 3 4 rfl) rfl) (hb 0 3 4 rfl)
      have t4 := hF3 _ _ _ _ (hT0 _ _ (hw 0 4 5 rfl) rfl) (hb 0 4 5 rfl)
      have t5 := hF3 _ _ _ _ (hT0 _ _ (hw 0 1 5 rfl) rfl) (hb 0 1 5 rfl)
      have t6 := hF3 _ _ _ _ (hT0 _ _ (hw 1 2 4 rfl) rfl) (hb 1 2 4 rfl)
      have t7 := hF3 _ _ _ _ (hT0 _ _ (hw 2 3 5 rfl) rfl) (hb 2 3 5 rfl)
      have t8 := hF3 _ _ _ _ (hT0 _ _ (hw 1 3 4 rfl) rfl) (hb 1 3 4 rfl)
      have t9 := hF3 _ _ _ _ (hT0 _ _ (hw 2 4 5 rfl) rfl) (hb 2 4 5 rfl)
      have t10 := hF3 _ _ _ _ (hT0 _ _ (hw 1 3 5 rfl) rfl) (hb 1 3 5 rfl)
      omega
    have hnl : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
      obtain ⟨w, hw, -, hiff⟩ := part1 _ _ _ _ z4Ext _ _ witnessNonSpinCocycle
      exact fun hL => hnc w hw (hiff.mp hL)
    exact ⟨⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩,
      ⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ => (z4Grp.mul_assoc _ _ _).symm⟩⟩,
      hnc, hnl, fun ⟨P⟩ => hnl ⟨⟨P.trans, P.proj_trans, P.diag, P.cocycle⟩⟩⟩
