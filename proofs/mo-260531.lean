import OMAStatements.S_mo_260531
import Mathlib

/-!
Parts (1)-(4) are diagram chases in the abstract homotopy category.
(1): `Ad_{w2 x} ~ Ad_{w1} ~ id` for every `x` (orthogonality is stable under right
multiplication), so `Ad_{w2} ~ id` and `Ad_v ~ Ad_{w2 v} ~ id`.
(2): `gamma = (beta (x) 1) ; assoc ; (1 (x) theta)`; both composites reduce, using
naturality, the triangle identity and the corner identity, to `1 (x) Ad_c ~ id`.
(3): reduce to (2) with `beta ; braid`, using `lunitInv ; braid = runitInv`.
(4): forward directions use `beta = runitInv ; (1 (x) phi) ; gamma` (and braiding).
(5): a one-object model with hom-sets `Bool` under `xor`, homotopy being equality.
-/

open OMA.S_mo_260531 in
theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  have P1 : ∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier),
      C.Homotopy (S.ad v) (C.id S.K) := by
    intro C S v
    have hx : ∀ x, C.Homotopy (S.ad (S.isom.mul S.isom.w2 x)) (C.id S.K) := fun x =>
      C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _
        (S.isom.orth_mul_right _ _ x S.isom.w1_orth_w2))) S.ad_w1_homotopy_id
    have h2 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) := by
      have h := hx S.isom.one
      rwa [S.ad_mul, S.ad_one, C.id_comp] at h
    have h3 := C.homotopy_comp (C.homotopy_refl (S.ad v)) h2
    rw [C.comp_id, ← S.ad_mul] at h3
    exact C.homotopy_trans (C.homotopy_symm h3) (hx v)
  have key : ∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) (X : C.Obj),
      C.Homotopy (C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi))
        (C.id S.K)) (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)))
        (C.id (C.tensor X S.K)) := by
    intro C S KH E X
    have hd : C.comp (C.tensorMap E.phi (C.id S.K)) E.theta =
        C.comp (C.lunit S.K) (S.ad E.cornerIsom) := by
      rw [← E.corner_eq_ad, ← C.comp_assoc, C.lunit_inv, C.id_comp]
    have e1 := C.tensorMap_comp (C.runitInv X) (C.tensorMap (C.id X) E.phi) (C.id S.K) (C.id S.K)
    rw [C.id_comp] at e1
    have e2 := C.tensorMap_comp (C.id X) (C.id X) (C.lunit S.K) (S.ad E.cornerIsom)
    rw [C.id_comp] at e2
    have heq : C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi))
        (C.id S.K)) (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)) =
        C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
      rw [e1, C.comp_assoc, ← C.comp_assoc (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K)),
        C.assoc_nat, C.comp_assoc, ← C.tensorMap_comp, C.id_comp, hd, e2,
        ← C.comp_assoc (C.assoc X C.unit S.K), C.triangle, ← C.comp_assoc, ← C.tensorMap_comp,
        C.inv_runit, C.id_comp, C.tensorMap_id, C.id_comp]
    rw [heq]
    have h := C.tensorMap_homotopy (C.homotopy_refl (C.id X)) (P1 C S E.cornerIsom)
    rwa [C.tensorMap_id] at h
  have P2 : ∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor A KH),
        C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
        C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
          (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) →
      IsStableHomotopyEquiv C S.K alpha := by
    rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    unfold IsStableHomotopyEquiv
    refine ⟨C.comp (C.tensorMap beta (C.id S.K))
      (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)), ?_, ?_⟩
    · have e : C.comp (C.tensorMap alpha (C.id S.K)) (C.comp (C.tensorMap beta (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta))) =
          C.comp (C.tensorMap (C.comp alpha beta) (C.id S.K))
            (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)) := by
        rw [← C.comp_assoc, ← C.tensorMap_comp, C.id_comp]
      rw [e]
      exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy h1 (C.homotopy_refl _))
        (C.homotopy_refl _)) (key C S KH E A)
    · have s1 : C.comp (C.tensorMap (C.id A) E.theta) (C.tensorMap alpha (C.id S.K)) =
          C.comp (C.tensorMap alpha (C.tensorMap (C.id KH) (C.id S.K)))
            (C.tensorMap (C.id B) E.theta) := by
        rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.id_comp, C.comp_id, C.comp_id,
          C.tensorMap_id, C.id_comp]
      have e : C.comp (C.comp (C.tensorMap beta (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)))
          (C.tensorMap alpha (C.id S.K)) =
          C.comp (C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K))
            (C.comp (C.assoc B KH S.K) (C.tensorMap (C.id B) E.theta)) := by
        rw [C.comp_assoc, C.comp_assoc, s1, ← C.comp_assoc (C.assoc A KH S.K),
          ← C.assoc_nat, C.comp_assoc, ← C.comp_assoc (C.tensorMap beta (C.id S.K)),
          ← C.tensorMap_comp, C.id_comp]
      rw [e]
      exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy h2 (C.homotopy_refl _))
        (C.homotopy_refl _)) (key C S KH E B)
  have LR : ∀ (C : CStarHomotopyCat) (X : C.Obj),
      C.comp (C.lunitInv X) (C.braid C.unit X) = C.runitInv X := by
    intro C X
    have h : C.comp (C.comp (C.lunitInv X) (C.braid C.unit X)) (C.runit X) = C.id X := by
      rw [← C.lunit_braid X, C.comp_assoc, ← C.comp_assoc (C.braid C.unit X), C.braid_inv,
        C.id_comp, C.inv_lunit]
    calc C.comp (C.lunitInv X) (C.braid C.unit X)
        = C.comp (C.comp (C.lunitInv X) (C.braid C.unit X))
            (C.comp (C.runit X) (C.runitInv X)) := by
          rw [C.runit_inv, C.comp_id]
      _ = C.runitInv X := by rw [← C.comp_assoc, h, C.id_comp]
  have RL : ∀ (C : CStarHomotopyCat) (X : C.Obj),
      C.comp (C.runitInv X) (C.braid X C.unit) = C.lunitInv X := by
    intro C X
    have h : C.comp (C.comp (C.runitInv X) (C.braid X C.unit)) (C.lunit X) = C.id X := by
      rw [C.comp_assoc, C.lunit_braid, C.inv_runit]
    calc C.comp (C.runitInv X) (C.braid X C.unit)
        = C.comp (C.comp (C.runitInv X) (C.braid X C.unit))
            (C.comp (C.lunit X) (C.lunitInv X)) := by
          rw [C.lunit_inv, C.comp_id]
      _ = C.lunitInv X := by rw [← C.comp_assoc, h, C.id_comp]
  have P3 : ∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor KH A),
        C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
        C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
          (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) →
      IsStableHomotopyEquiv C S.K alpha := by
    rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    have LB : ∀ X : C.Obj, C.comp (C.comp (C.lunitInv X) (C.tensorMap E.phi (C.id X)))
        (C.braid KH X) = C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi) := by
      intro X
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, LR]
    refine P2 C S KH E alpha ⟨C.comp beta (C.braid KH A), ?_, ?_⟩
    · rw [← C.comp_assoc, ← LB]
      exact C.homotopy_comp h1 (C.homotopy_refl _)
    · have e : C.comp (C.comp beta (C.braid KH A)) (C.tensorMap alpha (C.id KH)) =
          C.comp (C.comp beta (C.tensorMap (C.id KH) alpha)) (C.braid KH B) := by
        rw [C.comp_assoc, ← C.braid_nat, C.comp_assoc]
      rw [e, ← LB]
      exact C.homotopy_comp h2 (C.homotopy_refl _)
  have P4 : ∀ (C : CStarHomotopyCat) (S : CompactStabilization C)
      (E : CornerEmbeddingData C S S.K) {A B : C.Obj} (alpha : C.Hom A B),
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor A S.K),
          C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
          C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
            (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) ∧
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor S.K A),
          C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
          C.Homotopy (C.comp beta (C.tensorMap (C.id S.K) alpha))
            (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) := by
    intro C S E A B alpha
    have NR : C.comp alpha (C.runitInv B) =
        C.comp (C.runitInv A) (C.tensorMap alpha (C.id C.unit)) := by
      calc C.comp alpha (C.runitInv B)
          = C.comp (C.comp (C.comp (C.runitInv A) (C.runit A)) alpha) (C.runitInv B) := by
            rw [C.inv_runit, C.id_comp]
        _ = C.comp (C.runitInv A) (C.comp (C.comp (C.tensorMap alpha (C.id C.unit))
              (C.runit B)) (C.runitInv B)) := by
            rw [C.runit_nat, C.comp_assoc, C.comp_assoc, C.comp_assoc]
        _ = C.comp (C.runitInv A) (C.tensorMap alpha (C.id C.unit)) := by
            rw [C.comp_assoc, C.runit_inv, C.comp_id]
    have s3 : C.comp (C.tensorMap alpha (C.id C.unit)) (C.tensorMap (C.id B) E.phi) =
        C.comp (C.tensorMap (C.id A) E.phi) (C.tensorMap alpha (C.id S.K)) := by
      rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    have RB : ∀ X : C.Obj, C.comp (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi))
        (C.braid X S.K) = C.comp (C.lunitInv X) (C.tensorMap E.phi (C.id X)) := by
      intro X
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, RL]
    have hR : IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor A S.K),
          C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
          C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
            (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) := by
      constructor
      · rintro ⟨gamma, g1, g2⟩
        refine ⟨C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) gamma), ?_, ?_⟩
        · have e : C.comp alpha (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) gamma)) =
              C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))
                (C.comp (C.tensorMap alpha (C.id S.K)) gamma) := by
            rw [← C.comp_assoc, NR, C.comp_assoc, ← C.comp_assoc (C.tensorMap alpha (C.id C.unit)),
              s3, C.comp_assoc, C.comp_assoc]
          rw [e]
          have h := C.homotopy_comp
            (C.homotopy_refl (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))) g1
          rwa [C.comp_id] at h
        · have e : C.comp (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) gamma))
              (C.tensorMap alpha (C.id S.K)) =
              C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))
                (C.comp gamma (C.tensorMap alpha (C.id S.K))) := by
            rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
          rw [e]
          have h := C.homotopy_comp
            (C.homotopy_refl (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) g2
          rwa [C.comp_id] at h
      · exact P2 C S S.K E alpha
    refine ⟨hR, ?_⟩
    constructor
    · intro hs
      obtain ⟨br, hb1, hb2⟩ := hR.mp hs
      refine ⟨C.comp br (C.braid A S.K), ?_, ?_⟩
      · rw [← C.comp_assoc, ← RB]
        exact C.homotopy_comp hb1 (C.homotopy_refl _)
      · have e : C.comp (C.comp br (C.braid A S.K)) (C.tensorMap (C.id S.K) alpha) =
            C.comp (C.comp br (C.tensorMap alpha (C.id S.K))) (C.braid B S.K) := by
          rw [C.comp_assoc, ← C.braid_nat, C.comp_assoc]
        rw [e, ← RB]
        exact C.homotopy_comp hb2 (C.homotopy_refl _)
    · exact P3 C S S.K E alpha
  refine ⟨P1, P2, P3, P4, ⟨{
      Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => false
      comp := fun f g => xor f g
      id_comp := fun f => by cases f <;> rfl
      comp_id := fun f => by cases f <;> rfl
      comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
      Homotopy := fun f g => f = g
      homotopy_refl := fun _ => rfl
      homotopy_symm := fun h => Eq.symm h
      homotopy_trans := fun h1 h2 => Eq.trans h1 h2
      homotopy_comp := fun h1 h2 => congrArg₂ (fun a b : Bool => xor a b) h1 h2
      tensor := fun _ _ => ()
      unit := ()
      tensorMap := fun f g => xor f g
      tensorMap_id := fun _ _ => rfl
      tensorMap_comp := fun f₁ f₂ g₁ g₂ => by
        cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
      tensorMap_homotopy := fun h1 h2 => congrArg₂ (fun a b : Bool => xor a b) h1 h2
      assoc := fun _ _ _ => false
      assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
      lunit := fun _ => false
      lunitInv := fun _ => false
      lunit_inv := fun _ => rfl
      inv_lunit := fun _ => rfl
      lunit_nat := fun f => by cases f <;> rfl
      runit := fun _ => false
      runitInv := fun _ => false
      runit_inv := fun _ => rfl
      inv_runit := fun _ => rfl
      runit_nat := fun f => by cases f <;> rfl
      triangle := fun _ _ => rfl
      braid := fun _ _ => false
      braid_inv := fun _ _ => rfl
      braid_nat := fun f g => by cases f <;> cases g <;> rfl
      lunit_braid := fun _ => rfl }, {
      K := ()
      isom := {
        Carrier := Unit
        one := ()
        mul := fun _ _ => ()
        Orthogonal := fun _ _ => True
        orth_mul_right := fun _ _ _ _ => trivial
        w1 := ()
        w2 := ()
        w1_orth_w2 := trivial }
      ad := fun _ => false
      ad_one := rfl
      ad_mul := fun _ _ => rfl
      ad_homotopy_of_orth := fun _ _ _ => rfl
      ad_w1_homotopy_id := rfl }, ⟨{
      phi := false
      theta := false
      thetaInv := false
      theta_inv := rfl
      inv_theta := rfl
      cornerIsom := ()
      corner_eq_ad := rfl }⟩, (), (), true, false, fun h => by cases h⟩,
    ⟨⟨fun n => 2 * n, fun m n (h : 2 * m = 2 * n) => by omega⟩,
      ⟨fun n => 2 * n + 1, fun m n (h : 2 * m + 1 = 2 * n + 1) => by omega⟩,
      fun m n (h : 2 * m = 2 * n + 1) => by omega⟩, ?_, ?_⟩
  · intro d hd
    have : NeZero d := ⟨by omega⟩
    let e : Fin d × ℕ ≃ ℕ := (Equiv.prodComm (Fin d) ℕ).trans (Nat.divModEquiv d).symm
    exact ⟨⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩⟩
  · exact ⟨⟨Nat.pairEquiv, Nat.pairEquiv.symm, Nat.pairEquiv.symm_apply_apply,
      Nat.pairEquiv.apply_symm_apply⟩⟩
