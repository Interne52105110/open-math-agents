import OMAStatements.S_mo_302678
import Mathlib

/-!
Part 1: for `f ⊣ u` the maps `Φ β = λ ; (η ▹ a) ; assoc ; (f ◃ β)` and
`Ψ α = (u ◃ α) ; assoc⁻¹ ; (ε ▹ b) ; λ` are mutually inverse (triangle identities, interchange and
the whiskering coherences, with all 1-cell transports collapsed by proof irrelevance), and they are
natural; they give both extension structures. Part 2: extensions are unique up to invertible
2-cells, `mate2` carries isomorphisms to isomorphisms, `mate (y_B ; P f) = f ; y♯_B`, and
`f ; y♯_B` is a right extension by part 1. Part 3: the indiscrete 2-category on `Type`.
-/

open OMA.S_mo_302678 in
theorem OMA.solution : type_of% @OMA.S_mo_302678.main := by
  have P1 : ∀ (K : Strict2Cat) (A B X : K.Obj) (adj : Adjunction K A B),
      (∀ y : K.Hom A X, Nonempty (IsLeftExt K y adj.f (K.comp1 adj.u y))) ∧
      (∀ y' : K.Hom B X, Nonempty (IsRightExt K y' adj.u (K.comp1 adj.f y'))) := by
    intro K A B X adj
    have Er : ∀ {P Q : K.Obj} {x : K.Hom P Q} (p : x = x), eqToTwoCell K p = K.id2 x := by
      intro P Q x p
      cases p
      rfl
    have Et : ∀ {P Q : K.Obj} {x y z : K.Hom P Q} (p : x = y) (q : y = z),
        K.vcomp (eqToTwoCell K p) (eqToTwoCell K q) = eqToTwoCell K (p.trans q) := by
      intro P Q x y z p q
      subst p q
      simp only [Er]
      exact K.id2_vcomp _
    have EwL : ∀ {P Q R : K.Obj} (g : K.Hom P Q) {g₁ g₂ : K.Hom Q R} (p : g₁ = g₂),
        K.whiskerL g (eqToTwoCell K p) = eqToTwoCell K (congrArg (K.comp1 g) p) := by
      intro P Q R g g₁ g₂ p
      subst p
      simp only [Er]
      exact K.whiskerL_id2 _ _
    have EwR : ∀ {P Q R : K.Obj} {f₁ f₂ : K.Hom P Q} (p : f₁ = f₂) (g : K.Hom Q R),
        K.whiskerR (eqToTwoCell K p) g = eqToTwoCell K (congrArg (fun z => K.comp1 z g) p) := by
      intro P Q R f₁ f₂ p g
      subst p
      simp only [Er]
      exact K.whiskerR_id2 _ _
    have Mg : ∀ {P Q : K.Obj} {x y z w : K.Hom P Q} (p : x = y) (q : y = z) (Z : K.TwoCell z w),
        K.vcomp (eqToTwoCell K p) (K.vcomp (eqToTwoCell K q) Z) =
          K.vcomp (eqToTwoCell K (p.trans q)) Z := by
      intro P Q x y z w p q Z
      rw [← K.vassoc, Et]
    have Cn : ∀ {P Q : K.Obj} {a b c d : K.Hom P Q} (X1 : K.TwoCell a b) (X2 : K.TwoCell b d)
        (Y1 : K.TwoCell a c) (Y2 : K.TwoCell c d), K.vcomp X1 X2 = K.vcomp Y1 Y2 →
        ∀ {e : K.Hom P Q} (Z : K.TwoCell d e),
          K.vcomp X1 (K.vcomp X2 Z) = K.vcomp Y1 (K.vcomp Y2 Z) := by
      intro P Q a b c d X1 X2 Y1 Y2 h e Z
      rw [← K.vassoc, h, K.vassoc]
    have C3 : ∀ {P Q : K.Obj} {a b c d e : K.Hom P Q} (X1 : K.TwoCell a b) (X2 : K.TwoCell b c)
        (X3 : K.TwoCell c d) (W : K.TwoCell a d), K.vcomp X1 (K.vcomp X2 X3) = W →
        ∀ (Z : K.TwoCell d e), K.vcomp X1 (K.vcomp X2 (K.vcomp X3 Z)) = K.vcomp W Z := by
      intro P Q a b c d e X1 X2 X3 W h Z
      rw [← h, K.vassoc, K.vassoc]
    have MvX : ∀ {P Q : K.Obj} {a b c d : K.Hom P Q} (X : K.TwoCell a b) (Y : K.TwoCell c d)
        (p : b = d) (q : a = c), K.vcomp X (eqToTwoCell K p) = K.vcomp (eqToTwoCell K q) Y →
        ∀ {e : K.Hom P Q} (Z : K.TwoCell b e),
          K.vcomp X Z = K.vcomp (eqToTwoCell K q) (K.vcomp Y (K.vcomp (eqToTwoCell K p.symm) Z)) := by
      intro P Q a b c d X Y p q h e Z
      subst p q
      simp only [Er, K.vcomp_id2, K.id2_vcomp] at h ⊢
      rw [h]
    have MvY : ∀ {P Q : K.Obj} {a b c d : K.Hom P Q} (X : K.TwoCell a b) (Y : K.TwoCell c d)
        (p : b = d) (q : a = c), K.vcomp X (eqToTwoCell K p) = K.vcomp (eqToTwoCell K q) Y →
        ∀ {e : K.Hom P Q} (Z : K.TwoCell d e),
          K.vcomp Y Z = K.vcomp (eqToTwoCell K q.symm) (K.vcomp X (K.vcomp (eqToTwoCell K p) Z)) := by
      intro P Q a b c d X Y p q h e Z
      subst p q
      simp only [Er, K.vcomp_id2, K.id2_vcomp] at h ⊢
      rw [h]
    obtain ⟨f, u, η, ε, tL, tR⟩ := adj
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ (a : K.Hom A X) (b : K.Hom B X),
        K.TwoCell (K.comp1 u a) b → K.TwoCell a (K.comp1 f b),
        ∀ a b β, Φ a b β = K.vcomp (eqToTwoCell K (K.id1_comp1 a).symm)
          (K.vcomp (K.whiskerR η a) (K.vcomp (eqToTwoCell K (K.assoc1 f u a)) (K.whiskerL f β))) :=
      ⟨_, fun _ _ _ => rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ (a : K.Hom A X) (b : K.Hom B X),
        K.TwoCell a (K.comp1 f b) → K.TwoCell (K.comp1 u a) b,
        ∀ a b α, Ψ a b α = K.vcomp (K.whiskerL u α) (K.vcomp (eqToTwoCell K (K.assoc1 u f b).symm)
          (K.vcomp (K.whiskerR ε b) (eqToTwoCell K (K.id1_comp1 b)))) :=
      ⟨_, fun _ _ _ => rfl⟩
    have NΦ : ∀ (a : K.Hom A X) (b b' : K.Hom B X) (β : K.TwoCell (K.comp1 u a) b)
        (γ : K.TwoCell b b'), Φ a b' (K.vcomp β γ) = K.vcomp (Φ a b β) (K.whiskerL f γ) := by
      intro a b b' β γ
      simp only [hΦ, K.whiskerL_vcomp, K.vassoc]
    have NΨ : ∀ (a a' : K.Hom A X) (b : K.Hom B X) (β : K.TwoCell a a')
        (α : K.TwoCell a' (K.comp1 f b)), Ψ a b (K.vcomp β α) = K.vcomp (K.whiskerL u β) (Ψ a' b α) := by
      intro a a' b β α
      simp only [hΨ, K.whiskerL_vcomp, K.vassoc]
    have ΨΦ : ∀ (a : K.Hom A X) (b : K.Hom B X) (β : K.TwoCell (K.comp1 u a) b), Ψ a b (Φ a b β) = β := by
      intro a b β
      have TR := congrArg (fun t => K.whiskerR t a) tR
      simp only [K.whiskerR_vcomp, EwR, Et] at TR
      rw [hΨ, hΦ]
      simp only [K.whiskerL_vcomp, K.vassoc, EwL]
      rw [MvY _ _ (K.assoc1 u f b) (K.assoc1 u f (K.comp1 u a)) (K.whiskerL_comp1 u f β)]
      rw [MvX _ _ (K.assoc1 u (K.comp1 f u) a).symm (K.assoc1 u (K.id1 A) a).symm
        (K.whiskerL_whiskerR u η a)]
      simp only [Mg, Er, K.id2_vcomp]
      rw [← Cn _ _ _ _ (K.interchange ε β)]
      rw [MvX _ _ (K.id1_comp1 b) (K.id1_comp1 (K.comp1 u a)) (K.whiskerL_id1 β)]
      rw [MvX _ _ (K.assoc1 (K.id1 B) u a).symm (K.assoc1 (K.comp1 u f) u a).symm
        (K.whiskerR_comp1 ε u a)]
      simp only [Mg, Et, Er, K.vcomp_id2]
      rw [C3 _ _ _ _ TR]
      simp only [Mg, Er, K.id2_vcomp]
    have ΦΨ : ∀ (a : K.Hom A X) (b : K.Hom B X) (α : K.TwoCell a (K.comp1 f b)), Φ a b (Ψ a b α) = α := by
      intro a b α
      have TL := congrArg (fun t => K.whiskerR t b) tL
      simp only [K.whiskerR_vcomp, EwR, Et] at TL
      rw [hΦ, hΨ]
      simp only [K.whiskerL_vcomp, EwL]
      rw [MvY _ _ (K.assoc1 f u (K.comp1 f b)) (K.assoc1 f u a) (K.whiskerL_comp1 f u α)]
      simp only [Mg, Er, K.id2_vcomp]
      rw [Cn _ _ _ _ (K.interchange η α)]
      rw [MvX _ _ (K.id1_comp1 (K.comp1 f b)) (K.id1_comp1 a) (K.whiskerL_id1 α)]
      rw [MvX _ _ (K.assoc1 (K.comp1 f u) f b).symm (K.assoc1 (K.id1 A) f b).symm
        (K.whiskerR_comp1 η f b)]
      rw [MvX _ _ (K.assoc1 f (K.id1 B) b).symm (K.assoc1 f (K.comp1 u f) b).symm
        (K.whiskerL_whiskerR f ε b)]
      simp only [Mg, Et, Er, K.id2_vcomp]
      rw [C3 _ _ _ _ TL]
      simp only [Et, Er, K.vcomp_id2]
    exact ⟨fun y => ⟨⟨fun k => ⟨Φ y k, Ψ y k, fun β => ΨΦ y k β, fun α => ΦΨ y k α⟩,
        fun α β => NΦ y _ _ α β⟩⟩,
      fun y' => ⟨⟨fun k => ⟨Ψ k y', Φ k y', fun α => ΦΨ k y' α, fun β => ΨΦ k y' β⟩,
        fun α β => NΨ _ _ y' β α⟩⟩⟩
  refine ⟨fun K A B X adj y y' => ⟨(P1 K A B X adj).1 y, (P1 K A B X adj).2 y'⟩, ?_, ?_⟩
  · intro K Y A B adj eL eR hL hR
    obtain ⟨hR0⟩ := (P1 K A B (Y.Psharp B) adj).2 (Y.ySharp B)
    have hL0 := Y.yoneda_leftExt adj.f
    have keyL : ∀ {e e' : K.Hom B (Y.P A)} (h1 : IsLeftExt K (Y.y A) adj.f e)
        (h2 : IsLeftExt K (Y.y A) adj.f e'),
        K.vcomp ((h1.equiv e').symm (h2.equiv e' (K.id2 e')))
          ((h2.equiv e).symm (h1.equiv e (K.id2 e))) = K.id2 e := by
      intro e e' h1 h2
      apply (h1.equiv e).injective
      rw [h1.natural, Equiv.apply_symm_apply]
      have t := h2.natural (K.id2 e') ((h2.equiv e).symm (h1.equiv e (K.id2 e)))
      rw [K.id2_vcomp, Equiv.apply_symm_apply] at t
      exact t.symm
    have keyR : ∀ {e e' : K.Hom A (Y.Psharp B)} (h1 : IsRightExt K (Y.ySharp B) adj.u e)
        (h2 : IsRightExt K (Y.ySharp B) adj.u e'),
        K.vcomp ((h2.equiv e).symm (h1.equiv e (K.id2 e)))
          ((h1.equiv e').symm (h2.equiv e' (K.id2 e'))) = K.id2 e := by
      intro e e' h1 h2
      apply (h1.equiv e).injective
      rw [h1.natural, Equiv.apply_symm_apply]
      have t := h2.natural (K.id2 e') ((h2.equiv e).symm (h1.equiv e (K.id2 e)))
      rw [K.vcomp_id2, Equiv.apply_symm_apply] at t
      exact t.symm
    have trans : ∀ {P Q : K.Obj} {x y z : K.Hom P Q},
        Nonempty (TwoIso K x y) → Nonempty (TwoIso K y z) → Nonempty (TwoIso K x z) := by
      rintro P Q x y z ⟨i⟩ ⟨j⟩
      exact ⟨⟨K.vcomp i.hom j.hom, K.vcomp j.inv i.inv,
        by rw [K.vassoc, ← K.vassoc j.hom, j.hom_inv, K.id2_vcomp, i.hom_inv],
        by rw [K.vassoc, ← K.vassoc i.inv, i.inv_hom, K.id2_vcomp, j.inv_hom]⟩⟩
    have hm : Y.mate (K.comp1 (Y.y B) (Y.Pmap adj.f)) = K.comp1 adj.f (Y.ySharp B) := by
      rw [Y.mate_postcomp, Y.mate_y]
    have I1 : Nonempty (TwoIso K (Y.mate eL) (Y.mate (K.comp1 (Y.y B) (Y.Pmap adj.f)))) :=
      ⟨⟨Y.mate2 ((hL0.equiv eL).symm (hL.equiv eL (K.id2 eL))),
        Y.mate2 ((hL.equiv (K.comp1 (Y.y B) (Y.Pmap adj.f))).symm
          (hL0.equiv (K.comp1 (Y.y B) (Y.Pmap adj.f)) (K.id2 (K.comp1 (Y.y B) (Y.Pmap adj.f))))),
        by rw [← Y.mate2_vcomp, keyL hL hL0, Y.mate2_id],
        by rw [← Y.mate2_vcomp, keyL hL0 hL, Y.mate2_id]⟩⟩
    have I3 : Nonempty (TwoIso K (K.comp1 adj.f (Y.ySharp B)) eR) :=
      ⟨⟨(hR.equiv (K.comp1 adj.f (Y.ySharp B))).symm
          (hR0.equiv (K.comp1 adj.f (Y.ySharp B)) (K.id2 (K.comp1 adj.f (Y.ySharp B)))),
        (hR0.equiv eR).symm (hR.equiv eR (K.id2 eR)), keyR hR0 hR, keyR hR hR0⟩⟩
    rw [hm] at I1
    exact trans I1 I3
  · refine ⟨{
        Obj := Type, Hom := fun _ _ => Unit, TwoCell := fun _ _ => Unit,
        id1 := fun _ => (), comp1 := fun _ _ => (), id1_comp1 := fun _ => rfl,
        comp1_id1 := fun _ => rfl, assoc1 := fun _ _ _ => rfl, id2 := fun _ => (),
        vcomp := fun _ _ => (), id2_vcomp := fun _ => rfl, vcomp_id2 := fun _ => rfl,
        vassoc := fun _ _ _ => rfl, whiskerL := fun _ => fun _ => (), whiskerR := fun _ _ => (),
        whiskerL_id2 := fun _ _ => rfl, whiskerR_id2 := fun _ _ => rfl,
        whiskerL_vcomp := fun _ => fun _ _ => rfl, whiskerR_vcomp := fun _ _ _ => rfl,
        interchange := fun _ _ => rfl, whiskerL_id1 := fun _ => rfl, whiskerR_id1 := fun _ => rfl,
        whiskerL_comp1 := fun _ _ => fun _ => rfl, whiskerR_comp1 := fun _ _ _ => rfl,
        whiskerL_whiskerR := fun _ => fun _ _ => rfl },
      { P := fun Z => Z, Psharp := fun Z => Z, Pmap := fun _ => (), y := fun _ => (),
        ySharp := fun _ => (), mate := Equiv.refl Unit, mate2 := Equiv.refl Unit,
        mate2_id := fun _ => rfl, mate2_vcomp := fun _ _ => rfl, mate_y := fun _ => rfl,
        mate_postcomp := fun _ _ => rfl,
        yoneda_leftExt := fun _ => ⟨fun _ => Equiv.refl Unit, fun _ _ => rfl⟩ },
      Empty, Unit, { f := (), u := (), unit := (), counit := (), triL := rfl, triR := rfl }, ?_⟩
    intro h
    exact Empty.elim (cast h.symm ())
