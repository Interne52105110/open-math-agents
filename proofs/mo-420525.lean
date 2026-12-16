import OMAStatements.S_mo_420525
import Mathlib

/-!
Compute the torus maps in coordinates. Naturality identifies the boundary,
and injectivity identifies the relative class. Model the relative group by integers.
-/

open OMA.S_mo_420525 in
theorem OMA.solution : type_of% @OMA.S_mo_420525.main := by
  have dual : ∀ φ : TorusH1Coh, torusKron φ torusA = 1 → torusKron φ torusB = 0 →
      φ = torusADual := by
    rintro ⟨a,b,d,h⟩ h₁ h₂
    simp [torusKron, torusA, torusB] at h₁ h₂
    simp only [torusADual, TorusH1Coh.mk.injEq]
    exact ⟨h₁,h₂,by omega⟩
  refine ⟨?_, ⟨?_, ?_, ?_, dual, ⟨rfl,rfl⟩, ?_⟩, ?_, ?_⟩
  · intro φ h p q
    have e := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    unfold simplex3BdryOfCap simplex3CapOfBdry
    dsimp only
    split_ifs <;> omega
  · rintro ⟨⟨a,b⟩,h⟩
    have e := congrArg TorusC1.ca h
    change a + b = 0 at e
    exact ⟨a, congrArg (TorusC2.mk a) (show b = -a by omega)⟩
  · rintro ⟨a,b,d⟩
    constructor
    · intro h
      simp only [torusProjH1, Prod.mk.injEq] at h
      refine ⟨⟨a,0⟩, ?_⟩
      simp only [torusBdry2, TorusC1.mk.injEq]
      exact ⟨by omega,by omega,by omega⟩
    · rintro ⟨σ,h⟩
      rw [← h]
      simp [torusProjH1, torusBdry2]
  · intro φ c
    simp only [torusEvalChain, torusKron, torusProjH1, ← sub_eq_zero.mp φ.isCocycle]
    ring
  · refine ⟨fun x => ⟨x.2,-x.1,x.2 + -x.1,sub_self _⟩, ?_, ?_⟩
    · rintro ⟨a,b,d,h⟩
      simp [torusCap, torusProjH1, torusCapChain, torusFund, sub_eq_zero.mp h]
    · intro x
      simp [torusCap, torusProjH1, torusCapChain, torusFund]
  · intro K
    have e : K.FStar.toFun (K.iStar.toFun K.muStar) = torusADual := by
      apply dual
      · rw [K.kron_F_nat, K.kron_i_nat, K.kron_muStar_meridian]
      · rw [K.kron_F_nat, K.kron_i_nat, ← K.bdry2_seifert, K.exact_i_bdry2, K.kronX_zero_right]
    have nn (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
      calc
        _ = G.add (G.neg (G.neg x)) (G.add (G.neg x) x) := by
          rw [G.add_left_neg, G.add_zero]
        _ = x := by rw [← G.add_assoc, G.add_left_neg, G.zero_add]
    have b : K.bdry2.toFun (K.capX K.muStar K.fundX) = K.longitude := by
      rw [K.pd_almost_nat, K.bdry3_fundX, K.capBdry_neg_right, nn, K.cap_F_nat, e]
      rfl
    exact ⟨e,b,K.bdry2_inj _ _ (b.trans K.bdry2_seifert.symm),
      fun _ h => K.bdry2_inj _ _ (h.trans b.symm), K.kron_muStar_meridian⟩
  · let Z : AbGrp := ⟨Int,0,(· + ·),Neg.neg,Int.add_assoc,Int.zero_add,Int.add_zero,
      Int.add_left_neg,Int.add_comm⟩
    let K : KnotComplementData := {
      H1X := Z
      H2Rel := Z
      H3Rel := torusH2Grp
      H1CohX := Z
      H1Bdry := torusH1Grp
      H2Bdry := torusH2Grp
      H1CohBdry := torusH1CohGrp
      bdry2 := ⟨fun a => (0,a), fun _ _ => rfl⟩
      bdry3 := ⟨id, fun _ _ => rfl⟩
      iPush := ⟨Prod.fst, fun _ _ => rfl⟩
      iStar := ⟨fun a => ⟨a,0,a,by change (a : Int) + 0 - a = 0; simp⟩, fun _ _ => rfl⟩
      FPush1 := ⟨id, fun _ _ => rfl⟩
      FPush2 := ⟨id, fun _ _ => rfl⟩
      FStar := ⟨id, fun _ _ => rfl⟩
      kronX := fun a b => (a : Int) * b
      kronBdry := torusKron
      capX := fun a s => -((s : TorusH2).chain.cPlus * a)
      capBdry := torusCap
      fundX := torusH2Grp.neg torusFund
      muStar := (1 : Int)
      seifertClass := (1 : Int)
      kronX_zero_right := fun a => mul_zero (a : Int)
      kron_i_nat := by
        intro a x
        change (a : Int) * x.1 + 0 * x.2 = a * x.1
        simp
      kron_F_nat := fun _ _ => rfl
      capBdry_neg_right := by
        intro β σ
        simp [torusH1Grp, torusH2Grp, torusCap, torusProjH1, torusCapChain]
      cap_F_nat := fun _ _ => rfl
      pd_almost_nat := by
        intro a
        change ((0 : Int), -((-1 : Int) * a)) = (-((1 : Int) * 0 + 0), -((-1 : Int) * a + 0))
        simp
      bdry3_fundX := rfl
      exact_i_bdry2 := fun _ => rfl
      bdry2_inj := fun _ _ h => congrArg Prod.snd h
      bdry2_seifert := rfl
      kron_muStar_meridian := rfl }
    exact ⟨K, show (1 : Int) ≠ 0 by decide⟩
