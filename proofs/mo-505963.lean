import OMAStatements.S_mo_505963
import Mathlib

/-!
Parts 1-3 follow from exactness and from freeness/transitivity of the torsor actions.
Part 4 uses Lagrange and the first isomorphism theorem. Part 5 takes every group equal to
`ZMod 4 × ZMod 2`, with `ρ₁ = β₂ = ×2`, `β₁ = ρ₂ = (a, b) ↦ (2a, b)`, `w₂ = 0`,
`SpinC = H2Z` acting by translation and `detClass = ×2`.
-/

open OMA.S_mo_505963 in
theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  have h1 : ∀ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
      [AddCommGroup H2_2] [AddCommGroup H3Z]
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2),
      (Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0) ∧
      (∀ c₀ : CharLifts B w₂, Function.Bijective (translateCharLift c₀)) := by
    intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂
    constructor
    · constructor
      · rintro ⟨c⟩
        have hm : w₂ ∈ B.ρ₂.range := ⟨c.1, c.2⟩
        rw [← B.exact_H2_2] at hm
        exact hm
      · intro h
        have hm : w₂ ∈ B.β₂.ker := h
        rw [B.exact_H2_2] at hm
        obtain ⟨c, hc⟩ := hm
        exact ⟨⟨c, hc⟩⟩
    · intro c₀
      constructor
      · intro x y hxy
        apply Subtype.ext
        have h : c₀.1 + x.1 = c₀.1 + y.1 := congrArg Subtype.val hxy
        exact add_left_cancel h
      · intro c
        have hm : c.1 - c₀.1 ∈ B.ρ₂.ker := by
          rw [AddMonoidHom.mem_ker, map_sub, c.2, c₀.2, sub_self]
        rw [B.exact_H2Z_right] at hm
        refine ⟨⟨c.1 - c₀.1, hm⟩, ?_⟩
        apply Subtype.ext
        show c₀.1 + (c.1 - c₀.1) = c.1
        abel
  have h2 : ∀ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
      [AddCommGroup H2_2] [AddCommGroup H3Z]
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
      (S : SpinCSystem B w₂) (c : CharLifts B w₂),
      (∀ s : S.SpinC, S.detClass s = c → ∃ ℓ : S.RigidLift c, S.forget c ℓ = s) ∧
      (∀ ℓ₁ ℓ₂ : S.RigidLift c,
        S.forget c ℓ₁ = S.forget c ℓ₂ ↔
          ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂) ∧
      (∀ (ℓ : S.RigidLift c) (η : H1_2),
        S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker) := by
    intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S c
    have fix : ∀ (g : H2Z) (s : S.SpinC), S.spinCTorsor.act g s = s → g = 0 :=
      fun g s h => (S.spinCTorsor.act_free_trans s s).unique h (S.spinCTorsor.act_zero s)
    have key : ∀ (ℓ : S.RigidLift c) (η : H1_2),
        S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
      intro ℓ η
      rw [S.forget_equivariant]
      constructor
      · intro h
        exact fix _ _ h
      · intro h
        have h' : B.β₁ η = 0 := h
        rw [h', S.spinCTorsor.act_zero]
    refine ⟨?_, ?_, key⟩
    · intro s hs
      obtain ⟨ℓ⟩ := (S.liftTorsor c).nonempty
      obtain ⟨α, hα, -⟩ := S.spinCTorsor.act_free_trans (S.forget c ℓ) s
      have hα' : S.spinCTorsor.act α (S.forget c ℓ) = s := hα
      have h2α : mul2 H2Z α = 0 := by
        have e := S.detClass_equivariant α (S.forget c ℓ)
        rw [hα', hs, S.forget_detClass] at e
        have e' : mul2 H2Z α + c.1 = 0 + c.1 := by rw [← e, zero_add]
        exact add_right_cancel e'
      have hm : α ∈ (mul2 H2Z).ker := h2α
      rw [B.exact_H2Z_left] at hm
      obtain ⟨η, hη⟩ := hm
      exact ⟨(S.liftTorsor c).act η ℓ, by rw [S.forget_equivariant, hη, hα']⟩
    · intro ℓ₁ ℓ₂
      obtain ⟨η, hη, -⟩ := (S.liftTorsor c).act_free_trans ℓ₁ ℓ₂
      have hη' : (S.liftTorsor c).act η ℓ₁ = ℓ₂ := hη
      constructor
      · intro h
        have hk : η ∈ B.β₁.ker := (key ℓ₁ η).1 (by rw [hη', h])
        rw [B.exact_H1_2] at hk
        obtain ⟨α, hα⟩ := hk
        exact ⟨α, by rw [hα, hη']⟩
      · rintro ⟨α, hα⟩
        rw [← hα]
        exact ((key ℓ₁ (B.ρ₁ α)).2 (by rw [B.exact_H1_2]; exact ⟨α, rfl⟩)).symm
  have h3 : ∀ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
      [AddCommGroup H2_2] [AddCommGroup H3Z]
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
      (S : SpinCSystem B w₂),
      Function.Bijective (totalForgetQuot S) ∧
      (∀ (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
        (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s),
        Function.Bijective (fiberParam S s ℓ₀ hℓ₀)) := by
    intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S
    have P := fun c => h2 H1Z H1_2 H2Z H2_2 H3Z B w₂ S c
    constructor
    · constructor
      · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h
        obtain ⟨ℓ₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨ℓ₂, rfl⟩ := Quotient.exists_rep q₂
        have h' : S.forget c₁ ℓ₁ = S.forget c₂ ℓ₂ := h
        have hc : c₁ = c₂ := by rw [← S.forget_detClass c₁ ℓ₁, h', S.forget_detClass]
        subst hc
        exact congrArg (fun q => (⟨c₁, q⟩ : Σ c : CharLifts B w₂, GaugeQuotient S c))
          (Quotient.sound (s := gaugeOrbitSetoid S c₁) (((P c₁).2.1 ℓ₁ ℓ₂).1 h'))
      · intro s
        obtain ⟨ℓ, hℓ⟩ := (P (S.detClass s)).1 s rfl
        exact ⟨⟨S.detClass s, Quotient.mk _ ℓ⟩, hℓ⟩
    · intro s ℓ₀ hℓ₀
      constructor
      · rintro ⟨η₁, _⟩ ⟨η₂, _⟩ h
        have h' : (⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η₁ ℓ₀⟩ :
            Σ c : CharLifts B w₂, S.RigidLift c) =
            ⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η₂ ℓ₀⟩ :=
          congrArg Subtype.val h
        have h'' : (S.liftTorsor (S.detClass s)).act η₁ ℓ₀ =
            (S.liftTorsor (S.detClass s)).act η₂ ℓ₀ := eq_of_heq (Sigma.mk.inj h').2
        apply Subtype.ext
        exact ((S.liftTorsor (S.detClass s)).act_free_trans ℓ₀
          ((S.liftTorsor (S.detClass s)).act η₂ ℓ₀)).unique h'' rfl
      · rintro ⟨⟨c, ℓ⟩, h⟩
        have h' : S.forget c ℓ = s := h
        have hc : S.detClass s = c := by rw [← h', S.forget_detClass]
        subst hc
        obtain ⟨η, hη, -⟩ := (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ
        have hη' : (S.liftTorsor (S.detClass s)).act η ℓ₀ = ℓ := hη
        have hk : η ∈ B.β₁.ker :=
          ((P (S.detClass s)).2.2 ℓ₀ η).1 (by rw [hη', h', hℓ₀])
        refine ⟨⟨η, hk⟩, ?_⟩
        apply Subtype.ext
        show (⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η ℓ₀⟩ :
          Σ c : CharLifts B w₂, S.RigidLift c) = ⟨S.detClass s, ℓ⟩
        rw [hη']
  have tequiv : ∀ (G X : Type) [AddCommGroup G], AddGroupTorsor G X → Nonempty (G ≃ X) := by
    intro G X _ T
    obtain ⟨x₀⟩ := T.nonempty
    refine ⟨Equiv.ofBijective (fun g => T.act g x₀) ⟨?_, ?_⟩⟩
    · intro g₁ g₂ h
      exact (T.act_free_trans x₀ (T.act g₂ x₀)).unique h rfl
    · intro y
      obtain ⟨g, hg, -⟩ := T.act_free_trans x₀ y
      exact ⟨g, hg⟩
  have h4 : ∀ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
      [AddCommGroup H2_2] [AddCommGroup H3Z]
      [Fintype H1_2] [Fintype H2Z]
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
      (S : SpinCSystem B w₂),
      Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker ∧
      Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z ∧
      Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC ∧
      Nat.card S.SpinC = Nat.card H2Z := by
    intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ _ _ B w₂ S
    have hA : Nat.card H1_2 = Nat.card B.β₁.range * Nat.card B.β₁.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup B.β₁.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv]
    have hB : Nat.card H2Z = Nat.card B.β₁.range * Nat.card (mul2 H2Z).range := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mul2 H2Z).ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (mul2 H2Z)).toEquiv,
        B.exact_H2Z_left, mul_comm]
    have hS : Nat.card S.SpinC = Nat.card H2Z :=
      Nat.card_congr (tequiv H2Z S.SpinC S.spinCTorsor).some.symm
    obtain ⟨s₀⟩ := S.spinCTorsor.nonempty
    have hCL : Nat.card (mul2 H2Z).range = Nat.card (CharLifts B w₂) :=
      Nat.card_eq_of_bijective _ ((h1 H1Z H1_2 H2Z H2_2 H3Z B w₂).2 (S.detClass s₀))
    have hQ : Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC :=
      Nat.card_eq_of_bijective _ (h3 H1Z H1_2 H2Z H2_2 H3Z B w₂ S).1
    have hq : Nat.card (H1_2 ⧸ B.ρ₁.range) = Nat.card B.β₁.range := by
      rw [← B.exact_H1_2]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv
    have hR : Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) =
        Nat.card (CharLifts B w₂) * Nat.card H1_2 := by
      rw [← Nat.card_prod]
      exact Nat.card_congr ((Equiv.sigmaCongrRight fun c =>
        (tequiv H1_2 (S.RigidLift c) (S.liftTorsor c)).some.symm).trans
        (Equiv.sigmaEquivProd _ _))
    refine ⟨?_, ?_, ?_, hQ, hS⟩
    · rw [hA, hB]
      ring
    · rw [hq, hB]
    · rw [hR, hS, ← hCL, hA, hB]
      ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hcardK : ∀ φ : (ZMod 4 × ZMod 2) →+ (ZMod 4 × ZMod 2),
      Nat.card φ.ker = Fintype.card {x // φ x = 0} := by
    intro φ
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddMonoidHom.mem_ker)
  have hcardR : ∀ φ : (ZMod 4 × ZMod 2) →+ (ZMod 4 × ZMod 2),
      Nat.card φ.range = Fintype.card {x // ∃ y, φ y = x} := by
    intro φ
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddMonoidHom.mem_range)
  have E1 : ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))).ker =
      (mul2 (ZMod 4 × ZMod 2)).range := by
    have key : ∀ x : ZMod 4 × ZMod 2,
        ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) x = 0 ↔
          ∃ y, mul2 (ZMod 4 × ZMod 2) y = x := by decide
    exact AddSubgroup.ext fun x => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
      exact key x
  have E2 : (mul2 (ZMod 4 × ZMod 2)).ker =
      ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))).range := by
    have key : ∀ x : ZMod 4 × ZMod 2, mul2 (ZMod 4 × ZMod 2) x = 0 ↔
        ∃ y, ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) y = x := by decide
    exact AddSubgroup.ext fun x => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
      exact key x
  have hρ : ∀ s : ZMod 4 × ZMod 2,
      ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) (mul2 (ZMod 4 × ZMod 2) s) = 0 := by
    decide
  have hfd : ∀ c ℓ : ZMod 4 × ZMod 2,
      ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) c = 0 →
      mul2 (ZMod 4 × ZMod 2) (((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) ℓ +
        if c = 0 then 0 else ((1 : ZMod 4), (0 : ZMod 2))) = c := by
    decide
  have hG8 : Nat.card (ZMod 4 × ZMod 2) = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have Cr : Nat.card (mul2 (ZMod 4 × ZMod 2)).range = 2 := by
    rw [hcardR]
    decide
  have Ck : Nat.card ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))).ker = 2 := by
    rw [hcardK]
    decide
  have Cr4 : Nat.card ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))).range = 4 := by
    rw [hcardR]
    decide
  have Csig : Nat.card (Σ _ : {c : ZMod 4 × ZMod 2 //
      ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) c = 0}, ZMod 4 × ZMod 2) = 16 := by
    rw [Nat.card_congr (Equiv.sigmaEquivProd _ _), Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    decide
  refine ⟨ZMod 4 × ZMod 2, ZMod 4 × ZMod 2, ZMod 4 × ZMod 2, ZMod 4 × ZMod 2, ZMod 4 × ZMod 2,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨mul2 (ZMod 4 × ZMod 2), (mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2)),
      (mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2)), mul2 (ZMod 4 × ZMod 2),
      E1, E2, E1, E2⟩, 0,
    { SpinC := ZMod 4 × ZMod 2
      spinCTorsor := ⟨fun g x => g + x, ⟨0⟩, fun x => zero_add x,
        fun g₁ g₂ x => add_assoc g₁ g₂ x,
        fun x y => ⟨y - x, sub_add_cancel y x, fun _ hg => eq_sub_of_add_eq hg⟩⟩
      detClass := fun s => ⟨mul2 (ZMod 4 × ZMod 2) s, hρ s⟩
      detClass_equivariant := fun α s => map_add (mul2 (ZMod 4 × ZMod 2)) α s
      RigidLift := fun _ => ZMod 4 × ZMod 2
      liftTorsor := fun _ => ⟨fun g x => g + x, ⟨0⟩, fun x => zero_add x,
        fun g₁ g₂ x => add_assoc g₁ g₂ x,
        fun x y => ⟨y - x, sub_add_cancel y x, fun _ hg => eq_sub_of_add_eq hg⟩⟩
      forget := fun c ℓ => ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) ℓ +
        if c.1 = 0 then 0 else ((1 : ZMod 4), (0 : ZMod 2))
      forget_detClass := fun c ℓ => Subtype.ext (hfd c.1 ℓ c.2)
      forget_equivariant := fun _ η ℓ => by
        show ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) (η + ℓ) + _ =
          ((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) η +
            (((mul2 (ZMod 4)).prodMap (AddMonoidHom.id (ZMod 2))) ℓ + _)
        rw [map_add, add_assoc] }, ?_⟩
  refine ⟨hG8, Cr, Ck, Cr4, Csig, ?_⟩
  exact (Nat.card_eq_of_bijective _ (@h3 (ZMod 4 × ZMod 2) (ZMod 4 × ZMod 2) (ZMod 4 × ZMod 2)
    (ZMod 4 × ZMod 2) (ZMod 4 × ZMod 2) _ _ _ _ _ _ 0 _).1).trans hG8
