import OMAStatements.S_mo_323862
import Mathlib

/-!
Lift a projected element and correct its difference in the kernel.
Injectivity on the quotient follows by comparing two such lifts.
In the integer models subtract the two coordinates to remove the diagonal.
-/

open OMA.S_mo_323862 in
theorem OMA.solution : type_of% @OMA.S_mo_323862.main := by
  have cancel {M : Type} (G : AbGroup M) (x y : M) :
      G.add (G.neg x) (G.add x y) = y := by
    rw [← G.add_assoc, G.add_left_neg, G.zero_add]
  have negmap {M N : Type} {G : AbGroup M} {H : AbGroup N}
      (f : AbHom G H) (x : M) : f.toFun (G.neg x) = H.neg (f.toFun x) := by
    have e := f.map_add (G.neg x) x
    rw [G.add_left_neg, f.map_zero, H.add_comm] at e
    rw [← cancel H (f.toFun x) (f.toFun (G.neg x)), ← e, H.add_zero]
  have noOne (q : ℤ) (hq : 1 < q) : ¬ IntDiv q 1 := by
    rintro ⟨k, hk⟩
    by_cases h : k ≤ 0
    · nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro K M Q K' M' Q' D
    have iffSurj : (∀ k', ∃ k, D.fConn.toFun k = k') ↔
        ((∀ a b, D.fEt.toFun a = D.fEt.toFun b → a = b) ∧
        (∀ y, (∃ q, D.fEt.toFun q = D.ses₂.proj.toFun y) →
          ∃ x, D.fTot.toFun x = y)) := by
      constructor
      · intro sur
        have lift (x : M) (y : M') (h : D.ses₂.proj.toFun (D.fTot.toFun x) =
            D.ses₂.proj.toFun y) :
            ∃ z, D.fTot.toFun z = y ∧ D.ses₁.proj.toFun z = D.ses₁.proj.toFun x := by
          obtain ⟨k', hk⟩ := D.ses₂.exact_at_M
            (D.ses₂.GM.add (D.ses₂.GM.neg (D.fTot.toFun x)) y)
            (by rw [D.ses₂.proj.map_add, negmap, h, D.ses₂.GQ.add_left_neg])
          obtain ⟨k, rfl⟩ := sur k'
          refine ⟨D.ses₁.GM.add x (D.ses₁.incl.toFun k), ?_, ?_⟩
          · rw [D.fTot.map_add, D.comm_left, hk, ← D.ses₂.GM.add_assoc,
              D.ses₂.GM.add_comm (D.fTot.toFun x), D.ses₂.GM.add_left_neg,
              D.ses₂.GM.zero_add]
          · rw [D.ses₁.proj.map_add, D.ses₁.proj_incl, D.ses₁.GQ.add_zero]
        constructor
        · intro a b h
          obtain ⟨x, rfl⟩ := D.ses₁.proj_surj a
          obtain ⟨y, rfl⟩ := D.ses₁.proj_surj b
          obtain ⟨z, hz, he⟩ := lift x (D.fTot.toFun y) (by rw [D.comm_right, D.comm_right, h])
          rw [D.fTot_inj _ _ hz] at he
          exact he.symm
        · rintro y ⟨q, hq⟩
          obtain ⟨x, rfl⟩ := D.ses₁.proj_surj q
          obtain ⟨z, hz, _⟩ := lift x y (by rw [D.comm_right, hq])
          exact ⟨z, hz⟩
      · rintro ⟨inj, lift⟩ k'
        obtain ⟨x, hx⟩ := lift (D.ses₂.incl.toFun k')
          ⟨_, D.fEt.map_zero.trans (D.ses₂.proj_incl k').symm⟩
        obtain ⟨k, rfl⟩ := D.ses₁.exact_at_M x (inj _ _
          (by rw [← D.comm_right, hx, D.ses₂.proj_incl, D.fEt.map_zero]))
        exact ⟨k, D.ses₂.incl_inj _ _ ((D.comm_left k).symm.trans hx)⟩
    refine ⟨?_, iffSurj, ?_⟩
    · intro a b h
      exact D.ses₁.incl_inj _ _ (D.fTot_inj _ _ (by rw [D.comm_left, D.comm_left, h]))
    · intro h₁ h₂
      rw [iffSurj]
      exact ⟨fun h y => h.2 y ⟨_, D.fEt.map_zero.trans (h₂ _).symm⟩,
        fun h => ⟨fun a b _ => (h₁ a).trans (h₁ b).symm, fun y _ => h y⟩⟩
  · intro q hq
    have z : IntDiv q 0 := ⟨0, by ring⟩
    have inc : ∀ v, cmL1Split q v → cmL2Split q v :=
      fun v h => ⟨0, v, h, by simp⟩
    have iffD : ∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2) := by
      intro v
      constructor
      · rintro ⟨c, w, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
        exact ⟨a - b, by dsimp; rw [ha, hb]; ring⟩
      · intro h
        exact ⟨v.2, (v.1 - v.2, 0), ⟨h, z⟩, by simp⟩
    refine ⟨inc, iffD, ?_, fun b => ⟨b, (iffD _).mpr (by simpa using z)⟩,
      fun _ _ h => h.2, fun _ h => h.2, z, fun h => noOne q hq h.1⟩
    intro a
    rw [iffD]
    simp [cmL1Split, z]
  · intro g q hg hq
    have z : IntDiv q 0 := ⟨0, by ring⟩
    have inc : ∀ v, cmL1Dim g q v → cmL2Dim g q v :=
      fun v h => ⟨0, v, h, fun _ => (zero_add _).symm, fun _ => (zero_add _).symm⟩
    refine ⟨inc, ⟨⟨1, (fun _ => 0, fun _ => 0), ⟨fun _ => z, fun _ => z⟩,
      fun _ => rfl, fun _ => rfl⟩, fun h => noOne q hq (h.1 ⟨0, hg⟩)⟩, ?_⟩
    intro u
    refine ⟨?_, inc _⟩
    rintro ⟨c, w, hw, hu, hv⟩
    refine ⟨fun i => ?_, fun _ => z⟩
    obtain ⟨a, ha⟩ := hw.1 i
    obtain ⟨b, hb⟩ := hw.2 i
    refine ⟨a - b, ?_⟩
    have h := hv i
    change (0 : ℤ) = c + w.2 i at h
    rw [hu i, mul_sub, ← ha, ← hb]
    omega
